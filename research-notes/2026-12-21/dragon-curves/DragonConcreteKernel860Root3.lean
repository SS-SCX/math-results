import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DragonConcrete

abbrev ZPoly := List Int
def pAdd : ZPoly → ZPoly → ZPoly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::pAdd p q
def pScale (k : Int) (p : ZPoly) := p.map (k*·)
def pNeg := pScale (-1)
def pSub (p q : ZPoly) := pAdd p (pNeg q)
def pMul : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | _, [] => []
  | [a], q => pScale a q
  | a::b::p, q => pAdd (pScale a q) (0 :: pMul (b::p) q)
def pPow (p : ZPoly) : Nat → ZPoly
  | 0 => [1]
  | n+1 => pMul p (pPow p n)
abbrev CPoly := ZPoly × ZPoly
def cAdd (p q : CPoly) : CPoly := (pAdd p.1 q.1, pAdd p.2 q.2)
def cScale (k : Int) (p : CPoly) : CPoly := (pScale k p.1, pScale k p.2)
def cSub (p q : CPoly) : CPoly := cAdd p (cScale (-1) q)
def cMul (p q : CPoly) : CPoly := (pSub (pMul p.1 q.1) (pMul p.2 q.2), pAdd (pMul p.1 q.2) (pMul p.2 q.1))
def cDet (p q : CPoly) : ZPoly := pSub (pMul p.1 q.2) (pMul p.2 q.1)
def cNorm (p : CPoly) : ZPoly := pAdd (pMul p.1 p.1) (pMul p.2 p.2)
structure Map where
  m : CPoly
  c : CPoly
  d : Nat

def compose (M : Int) (p q : Map) : Map :=
  let A := pPow [M,M] q.d
  ⟨cMul p.m q.m, cAdd (cScale (2 ^ q.d) (pMul A p.c.1,pMul A p.c.2)) (cMul p.m q.c), p.d + q.d⟩

def ze : CPoly := ([],[])
def aa (M : Int) : ZPoly := [M,M]
def ww (L U : Int) : ZPoly := [L,U]
def mpF (L U M : Int) : Map := ⟨(aa M,ww L U),ze,1⟩
def mpG (L U M : Int) : Map := ⟨(pNeg (aa M),ww L U),(pScale 2 (aa M),[]),1⟩
def mpT (L U M : Int) : Map := ⟨(pNeg (pAdd (pMul (aa M) (aa M)) (pMul (ww L U) (ww L U))),[]),ze,2⟩
def mpU (L U M : Int) : Map := cMul ((aa M),pNeg (ww L U)) ((aa M),pNeg (ww L U)) |> fun N => ⟨N,ze,2⟩

def pp (d : Nat) (p : ZPoly) : Bool :=
  (p.length == d+1) && p.all (fun c => decide (0 < c))

def diskPoly (D : ZPoly) (p q : Map) : ZPoly :=
  let J := cAdd (cScale 2 (cSub p.c q.c)) (cSub p.m q.m)
  pSub (pScale 10000 (cNorm J)) (pScale 169744 (pPow D p.d))

def segmentPos (d : Nat) (p q : Map) (sgn : Int) : Bool :=
  pp (2*d) (pScale sgn (cDet p.m (cSub q.c p.c))) &&
  pp (2*d) (pScale sgn (cDet p.m (cSub (cAdd q.c q.m) p.c)))

def witness (D : ZPoly) (p q : Map) (c : Char) : Bool :=
  if p.d != q.d then false else
  match c with
  | '0' => pp (2*p.d) (diskPoly D p q)
  | '1' => segmentPos p.d p q 1
  | '2' => segmentPos p.d p q (-1)
  | '3' => segmentPos p.d q p 1
  | '4' => segmentPos p.d q p (-1)
  | _ => false

def visit (M : Int) (D : ZPoly) (f g : Map) : Nat → Map → Map → List Char → Option (List Char)
  | 0, _, _, _ => none
  | _+1, _, _, [] => none
  | k+1, p, q, c::rest =>
    if witness D p q c then
      if c == '0' then some rest else do
        let pf := compose M p f
        let pg := compose M p g
        let qf := compose M q f
        let qg := compose M q g
        let a ← visit M D f g k pf qf rest
        let b ← visit M D f g k pf qg a
        let c ← visit M D f g k pg qf b
        visit M D f g k pg qg c
    else none

def check (L U M : Int) (r : Nat) (txt : String) : Bool :=
  let f := mpF L U M
  let g := mpG L U M
  let t := mpT L U M
  let u := mpU L U M
  let D := pAdd (pMul (aa M) (aa M)) (pMul (ww L U) (ww L U))
  let (p,q) := match r with
    | 0 => (compose M f f,compose M g f)
    | 1 => (compose M f f,compose M g g)
    | 2 => (compose M f g,compose M g f)
    | 3 => (compose M t f,compose M u g)
    | 4 => (compose M t g,compose M u f)
    | _ => (compose M t g,compose M u g)
  visit M D f g 18 p q txt.toList == some []

end DragonConcrete


theorem root860_3 : DragonConcrete.check 860 861 1000 3 "110200002000022000000014000020030000020000222000000001100020000100002000000202000004100001000000400031110000000000000" = true := by decide +kernel
#print axioms root860_3


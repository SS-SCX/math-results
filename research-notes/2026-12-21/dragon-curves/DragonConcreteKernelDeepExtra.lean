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


theorem root861_3 : DragonConcrete.check 861 862 1000 3 "1102000020000220000000140000200300000200002220000000011000200001000020000002020000041000010000004000311100020000000000000" = true := by decide +kernel
#print axioms root861_3
theorem root862_3 : DragonConcrete.check 862 863 1000 3 "1102000020000220000000140000200300000200002220000000011000200001000020000002020000041000010000004000311100020000000000000" = true := by decide +kernel
#print axioms root862_3
theorem root863_3 : DragonConcrete.check 863 864 1000 3 "11020000200002200000001400002003000002000022200000000110002000010000200000020200000410000100000040003111010000020000000000000" = true := by decide +kernel
#print axioms root863_3
theorem root864_3 : DragonConcrete.check 864 865 1000 3 "110200002000022000000014000020030000020000222000000001100020000100002000000202000010000410000100000040003111010000020000000000000" = true := by decide +kernel
#print axioms root864_3
theorem root865_3 : DragonConcrete.check 865 866 1000 3 "110200002000022000000014000020030000020000222000000001100020000100002000000202000010000410000100000040003111010000020000000000000" = true := by decide +kernel
#print axioms root865_3
theorem root866_3 : DragonConcrete.check 866 867 1000 3 "1102000020000220000000140000200300000200002220000000011000200001000200002000000202000010000410000100000040003111010000020000000000000" = true := by decide +kernel
#print axioms root866_3
theorem root867_3 : DragonConcrete.check 867 868 1000 3 "1102000020000220000000140000200300000200002220000000011000200001000200002000000202000010000410000100000040003111010000020000000000000" = true := by decide +kernel
#print axioms root867_3
theorem root868_3 : DragonConcrete.check 868 869 1000 3 "1102000020000220000000140000200300000200002220000000011000200001000200002000000202000010000410000100000040003111010000020000000000000" = true := by decide +kernel
#print axioms root868_3
theorem root869_3 : DragonConcrete.check 869 870 1000 3 "110200002000022000000014000020030000020000222000000001100020000100020000200000020200001000041000010000004000311101000020000200001000000000000" = true := by decide +kernel
#print axioms root869_3
theorem root870_3 : DragonConcrete.check 870 871 1000 3 "1102000020000220000000140000200300000200002220000000011000200001000200002000000202000010000411000000010000004000311101000020000200001000000000000" = true := by decide +kernel
#print axioms root870_3
theorem root871_3 : DragonConcrete.check 871 872 1000 3 "1102000020000220000000140000200300000200002220000000011000200001000200002000000202000010000411000000010000004000311101000020000200001000000000000" = true := by decide +kernel
#print axioms root871_3
theorem root872_3 : DragonConcrete.check 872 873 1000 3 "1102000020000220000000140000200300000200002220000000011000200001000200002000000202000010000411000000010000004000311101000020000200001000000000000" = true := by decide +kernel
#print axioms root872_3
theorem root873_3 : DragonConcrete.check 873 874 1000 3 "11020000200002200000001400002003000002000022200000000110002000010002000020000400000202000010000411000000010000004000311101000020000200001000000000000" = true := by decide +kernel
#print axioms root873_3
theorem root874_3 : DragonConcrete.check 874 875 1000 3 "110200002000022000000014000020030000020000222000000001100020000100020000200040000400000202000010000411000000010000004000311101000020000200001000000000000" = true := by decide +kernel
#print axioms root874_3
theorem root875_3 : DragonConcrete.check 875 876 1000 3 "1102000020000220000000140000200300000200002220000000011040000020000100020000200040000400000202000010000411000000010000004000311101000020000200001000000000000" = true := by decide +kernel
#print axioms root875_3
theorem root876_3 : DragonConcrete.check 876 877 1000 3 "110200002000022000000014000020030000020000222000000001104000002000010002000020004000040000020200001000041100000001100000000040003111100001000020000200001000000000000" = true := by decide +kernel
#print axioms root876_3
theorem root877_3 : DragonConcrete.check 877 878 1000 3 "110200002000022000000014000020030000020000222000000001104000002000010002000020004000040000020200001000041100000001100000000040003111100001000020000200001000000000000" = true := by decide +kernel
#print axioms root877_3
theorem root878_3 : DragonConcrete.check 878 879 1000 3 "1102000020000220000000140000200300000200002220000000011040000020000100020000200040000400000202000010000411000000011000000000400031111000010000200002000010000300000000000" = true := by decide +kernel
#print axioms root878_3
theorem root879_3 : DragonConcrete.check 879 880 1000 3 "1102000020000220000010000014000020030000020000222000000001104000002000010002000020004000040000020200001000041100000001100020000000004000311110000100020000200002000010000300000000000" = true := by decide +kernel
#print axioms root879_3

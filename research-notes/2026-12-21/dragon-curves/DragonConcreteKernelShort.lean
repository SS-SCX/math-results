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


theorem root860_0 : DragonConcrete.check 860 861 1000 0 "20000" = true := by decide +kernel
#print axioms root860_0
theorem root860_1 : DragonConcrete.check 860 861 1000 1 "20000" = true := by decide +kernel
#print axioms root860_1
theorem root860_2 : DragonConcrete.check 860 861 1000 2 "10110000020000000" = true := by decide +kernel
#print axioms root860_2

theorem root860_4 : DragonConcrete.check 860 861 1000 4 "100200000" = true := by decide +kernel
#print axioms root860_4
theorem root860_5 : DragonConcrete.check 860 861 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root860_5
theorem root861_0 : DragonConcrete.check 861 862 1000 0 "20000" = true := by decide +kernel
#print axioms root861_0
theorem root861_1 : DragonConcrete.check 861 862 1000 1 "20000" = true := by decide +kernel
#print axioms root861_1
theorem root861_2 : DragonConcrete.check 861 862 1000 2 "10110000020000000" = true := by decide +kernel
#print axioms root861_2

theorem root861_4 : DragonConcrete.check 861 862 1000 4 "100200000" = true := by decide +kernel
#print axioms root861_4
theorem root861_5 : DragonConcrete.check 861 862 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root861_5
theorem root862_0 : DragonConcrete.check 862 863 1000 0 "20000" = true := by decide +kernel
#print axioms root862_0
theorem root862_1 : DragonConcrete.check 862 863 1000 1 "20000" = true := by decide +kernel
#print axioms root862_1
theorem root862_2 : DragonConcrete.check 862 863 1000 2 "10110000020000000" = true := by decide +kernel
#print axioms root862_2

theorem root862_4 : DragonConcrete.check 862 863 1000 4 "100200000" = true := by decide +kernel
#print axioms root862_4
theorem root862_5 : DragonConcrete.check 862 863 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root862_5
theorem root863_0 : DragonConcrete.check 863 864 1000 0 "20000" = true := by decide +kernel
#print axioms root863_0
theorem root863_1 : DragonConcrete.check 863 864 1000 1 "20000" = true := by decide +kernel
#print axioms root863_1
theorem root863_2 : DragonConcrete.check 863 864 1000 2 "10110000020000000" = true := by decide +kernel
#print axioms root863_2

theorem root863_4 : DragonConcrete.check 863 864 1000 4 "100200000" = true := by decide +kernel
#print axioms root863_4
theorem root863_5 : DragonConcrete.check 863 864 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root863_5
theorem root864_0 : DragonConcrete.check 864 865 1000 0 "20000" = true := by decide +kernel
#print axioms root864_0
theorem root864_1 : DragonConcrete.check 864 865 1000 1 "20000" = true := by decide +kernel
#print axioms root864_1
theorem root864_2 : DragonConcrete.check 864 865 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root864_2

theorem root864_4 : DragonConcrete.check 864 865 1000 4 "100200000" = true := by decide +kernel
#print axioms root864_4
theorem root864_5 : DragonConcrete.check 864 865 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root864_5
theorem root865_0 : DragonConcrete.check 865 866 1000 0 "20000" = true := by decide +kernel
#print axioms root865_0
theorem root865_1 : DragonConcrete.check 865 866 1000 1 "20000" = true := by decide +kernel
#print axioms root865_1
theorem root865_2 : DragonConcrete.check 865 866 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root865_2

theorem root865_4 : DragonConcrete.check 865 866 1000 4 "100200000" = true := by decide +kernel
#print axioms root865_4
theorem root865_5 : DragonConcrete.check 865 866 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root865_5
theorem root866_0 : DragonConcrete.check 866 867 1000 0 "20000" = true := by decide +kernel
#print axioms root866_0
theorem root866_1 : DragonConcrete.check 866 867 1000 1 "20000" = true := by decide +kernel
#print axioms root866_1
theorem root866_2 : DragonConcrete.check 866 867 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root866_2

theorem root866_4 : DragonConcrete.check 866 867 1000 4 "100200000" = true := by decide +kernel
#print axioms root866_4
theorem root866_5 : DragonConcrete.check 866 867 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root866_5
theorem root867_0 : DragonConcrete.check 867 868 1000 0 "20000" = true := by decide +kernel
#print axioms root867_0
theorem root867_1 : DragonConcrete.check 867 868 1000 1 "20000" = true := by decide +kernel
#print axioms root867_1
theorem root867_2 : DragonConcrete.check 867 868 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root867_2

theorem root867_4 : DragonConcrete.check 867 868 1000 4 "100200000" = true := by decide +kernel
#print axioms root867_4
theorem root867_5 : DragonConcrete.check 867 868 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root867_5
theorem root868_0 : DragonConcrete.check 868 869 1000 0 "20000" = true := by decide +kernel
#print axioms root868_0
theorem root868_1 : DragonConcrete.check 868 869 1000 1 "20000" = true := by decide +kernel
#print axioms root868_1
theorem root868_2 : DragonConcrete.check 868 869 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root868_2

theorem root868_4 : DragonConcrete.check 868 869 1000 4 "100200000" = true := by decide +kernel
#print axioms root868_4
theorem root868_5 : DragonConcrete.check 868 869 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root868_5
theorem root869_0 : DragonConcrete.check 869 870 1000 0 "20000" = true := by decide +kernel
#print axioms root869_0
theorem root869_1 : DragonConcrete.check 869 870 1000 1 "20000" = true := by decide +kernel
#print axioms root869_1
theorem root869_2 : DragonConcrete.check 869 870 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root869_2

theorem root869_4 : DragonConcrete.check 869 870 1000 4 "100200000" = true := by decide +kernel
#print axioms root869_4
theorem root869_5 : DragonConcrete.check 869 870 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root869_5
theorem root870_0 : DragonConcrete.check 870 871 1000 0 "20000" = true := by decide +kernel
#print axioms root870_0
theorem root870_1 : DragonConcrete.check 870 871 1000 1 "20000" = true := by decide +kernel
#print axioms root870_1
theorem root870_2 : DragonConcrete.check 870 871 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root870_2

theorem root870_4 : DragonConcrete.check 870 871 1000 4 "100200000" = true := by decide +kernel
#print axioms root870_4
theorem root870_5 : DragonConcrete.check 870 871 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root870_5
theorem root871_0 : DragonConcrete.check 871 872 1000 0 "20000" = true := by decide +kernel
#print axioms root871_0
theorem root871_1 : DragonConcrete.check 871 872 1000 1 "20000" = true := by decide +kernel
#print axioms root871_1
theorem root871_2 : DragonConcrete.check 871 872 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root871_2

theorem root871_4 : DragonConcrete.check 871 872 1000 4 "100200000" = true := by decide +kernel
#print axioms root871_4
theorem root871_5 : DragonConcrete.check 871 872 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root871_5
theorem root872_0 : DragonConcrete.check 872 873 1000 0 "20000" = true := by decide +kernel
#print axioms root872_0
theorem root872_1 : DragonConcrete.check 872 873 1000 1 "20000" = true := by decide +kernel
#print axioms root872_1
theorem root872_2 : DragonConcrete.check 872 873 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root872_2

theorem root872_4 : DragonConcrete.check 872 873 1000 4 "100200000" = true := by decide +kernel
#print axioms root872_4
theorem root872_5 : DragonConcrete.check 872 873 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root872_5
theorem root873_0 : DragonConcrete.check 873 874 1000 0 "20000" = true := by decide +kernel
#print axioms root873_0
theorem root873_1 : DragonConcrete.check 873 874 1000 1 "20000" = true := by decide +kernel
#print axioms root873_1
theorem root873_2 : DragonConcrete.check 873 874 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root873_2

theorem root873_4 : DragonConcrete.check 873 874 1000 4 "100200000" = true := by decide +kernel
#print axioms root873_4
theorem root873_5 : DragonConcrete.check 873 874 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root873_5
theorem root874_0 : DragonConcrete.check 874 875 1000 0 "20000" = true := by decide +kernel
#print axioms root874_0
theorem root874_1 : DragonConcrete.check 874 875 1000 1 "20000" = true := by decide +kernel
#print axioms root874_1
theorem root874_2 : DragonConcrete.check 874 875 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root874_2

theorem root874_4 : DragonConcrete.check 874 875 1000 4 "100200000" = true := by decide +kernel
#print axioms root874_4
theorem root874_5 : DragonConcrete.check 874 875 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root874_5
theorem root875_0 : DragonConcrete.check 875 876 1000 0 "20000" = true := by decide +kernel
#print axioms root875_0
theorem root875_1 : DragonConcrete.check 875 876 1000 1 "20000" = true := by decide +kernel
#print axioms root875_1
theorem root875_2 : DragonConcrete.check 875 876 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root875_2

theorem root875_4 : DragonConcrete.check 875 876 1000 4 "100200000" = true := by decide +kernel
#print axioms root875_4
theorem root875_5 : DragonConcrete.check 875 876 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root875_5
theorem root876_0 : DragonConcrete.check 876 877 1000 0 "20000" = true := by decide +kernel
#print axioms root876_0
theorem root876_1 : DragonConcrete.check 876 877 1000 1 "20000" = true := by decide +kernel
#print axioms root876_1
theorem root876_2 : DragonConcrete.check 876 877 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root876_2

theorem root876_4 : DragonConcrete.check 876 877 1000 4 "100200000" = true := by decide +kernel
#print axioms root876_4
theorem root876_5 : DragonConcrete.check 876 877 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root876_5
theorem root877_0 : DragonConcrete.check 877 878 1000 0 "20000" = true := by decide +kernel
#print axioms root877_0
theorem root877_1 : DragonConcrete.check 877 878 1000 1 "20000" = true := by decide +kernel
#print axioms root877_1
theorem root877_2 : DragonConcrete.check 877 878 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root877_2

theorem root877_4 : DragonConcrete.check 877 878 1000 4 "100200000" = true := by decide +kernel
#print axioms root877_4
theorem root877_5 : DragonConcrete.check 877 878 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root877_5
theorem root878_0 : DragonConcrete.check 878 879 1000 0 "20000" = true := by decide +kernel
#print axioms root878_0
theorem root878_1 : DragonConcrete.check 878 879 1000 1 "20000" = true := by decide +kernel
#print axioms root878_1
theorem root878_2 : DragonConcrete.check 878 879 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root878_2

theorem root878_4 : DragonConcrete.check 878 879 1000 4 "100200000" = true := by decide +kernel
#print axioms root878_4
theorem root878_5 : DragonConcrete.check 878 879 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root878_5
theorem root879_0 : DragonConcrete.check 879 880 1000 0 "20000" = true := by decide +kernel
#print axioms root879_0
theorem root879_1 : DragonConcrete.check 879 880 1000 1 "20000" = true := by decide +kernel
#print axioms root879_1
theorem root879_2 : DragonConcrete.check 879 880 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root879_2

theorem root879_4 : DragonConcrete.check 879 880 1000 4 "100200000" = true := by decide +kernel
#print axioms root879_4
theorem root879_5 : DragonConcrete.check 879 880 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root879_5
theorem root880_0 : DragonConcrete.check 880 881 1000 0 "20000" = true := by decide +kernel
#print axioms root880_0
theorem root880_1 : DragonConcrete.check 880 881 1000 1 "20000" = true := by decide +kernel
#print axioms root880_1
theorem root880_2 : DragonConcrete.check 880 881 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root880_2

theorem root880_4 : DragonConcrete.check 880 881 1000 4 "100200000" = true := by decide +kernel
#print axioms root880_4
theorem root880_5 : DragonConcrete.check 880 881 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root880_5
theorem root881_0 : DragonConcrete.check 881 882 1000 0 "20000" = true := by decide +kernel
#print axioms root881_0
theorem root881_1 : DragonConcrete.check 881 882 1000 1 "20000" = true := by decide +kernel
#print axioms root881_1
theorem root881_2 : DragonConcrete.check 881 882 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root881_2

theorem root881_4 : DragonConcrete.check 881 882 1000 4 "100200000" = true := by decide +kernel
#print axioms root881_4
theorem root881_5 : DragonConcrete.check 881 882 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root881_5
theorem root882_0 : DragonConcrete.check 882 883 1000 0 "20000" = true := by decide +kernel
#print axioms root882_0
theorem root882_1 : DragonConcrete.check 882 883 1000 1 "20000" = true := by decide +kernel
#print axioms root882_1
theorem root882_2 : DragonConcrete.check 882 883 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root882_2

theorem root882_4 : DragonConcrete.check 882 883 1000 4 "100200000" = true := by decide +kernel
#print axioms root882_4
theorem root882_5 : DragonConcrete.check 882 883 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root882_5
theorem root883_0 : DragonConcrete.check 883 884 1000 0 "20000" = true := by decide +kernel
#print axioms root883_0
theorem root883_1 : DragonConcrete.check 883 884 1000 1 "20000" = true := by decide +kernel
#print axioms root883_1
theorem root883_2 : DragonConcrete.check 883 884 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root883_2

theorem root883_4 : DragonConcrete.check 883 884 1000 4 "100200000" = true := by decide +kernel
#print axioms root883_4
theorem root883_5 : DragonConcrete.check 883 884 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root883_5
theorem root884_0 : DragonConcrete.check 884 885 1000 0 "20000" = true := by decide +kernel
#print axioms root884_0
theorem root884_1 : DragonConcrete.check 884 885 1000 1 "20000" = true := by decide +kernel
#print axioms root884_1
theorem root884_2 : DragonConcrete.check 884 885 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root884_2

theorem root884_4 : DragonConcrete.check 884 885 1000 4 "100200000" = true := by decide +kernel
#print axioms root884_4
theorem root884_5 : DragonConcrete.check 884 885 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root884_5
theorem root885_0 : DragonConcrete.check 885 886 1000 0 "20000" = true := by decide +kernel
#print axioms root885_0
theorem root885_1 : DragonConcrete.check 885 886 1000 1 "20000" = true := by decide +kernel
#print axioms root885_1
theorem root885_2 : DragonConcrete.check 885 886 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root885_2

theorem root885_4 : DragonConcrete.check 885 886 1000 4 "100200000" = true := by decide +kernel
#print axioms root885_4
theorem root885_5 : DragonConcrete.check 885 886 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root885_5
theorem root886_0 : DragonConcrete.check 886 887 1000 0 "20000" = true := by decide +kernel
#print axioms root886_0
theorem root886_1 : DragonConcrete.check 886 887 1000 1 "20000" = true := by decide +kernel
#print axioms root886_1
theorem root886_2 : DragonConcrete.check 886 887 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root886_2

theorem root886_4 : DragonConcrete.check 886 887 1000 4 "100200000" = true := by decide +kernel
#print axioms root886_4
theorem root886_5 : DragonConcrete.check 886 887 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root886_5
theorem root887_0 : DragonConcrete.check 887 888 1000 0 "20000" = true := by decide +kernel
#print axioms root887_0
theorem root887_1 : DragonConcrete.check 887 888 1000 1 "20000" = true := by decide +kernel
#print axioms root887_1
theorem root887_2 : DragonConcrete.check 887 888 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root887_2

theorem root887_4 : DragonConcrete.check 887 888 1000 4 "100200000" = true := by decide +kernel
#print axioms root887_4
theorem root887_5 : DragonConcrete.check 887 888 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root887_5
theorem root888_0 : DragonConcrete.check 888 889 1000 0 "20000" = true := by decide +kernel
#print axioms root888_0
theorem root888_1 : DragonConcrete.check 888 889 1000 1 "20000" = true := by decide +kernel
#print axioms root888_1
theorem root888_2 : DragonConcrete.check 888 889 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root888_2

theorem root888_4 : DragonConcrete.check 888 889 1000 4 "100200000" = true := by decide +kernel
#print axioms root888_4
theorem root888_5 : DragonConcrete.check 888 889 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root888_5
theorem root889_0 : DragonConcrete.check 889 890 1000 0 "20000" = true := by decide +kernel
#print axioms root889_0
theorem root889_1 : DragonConcrete.check 889 890 1000 1 "20000" = true := by decide +kernel
#print axioms root889_1
theorem root889_2 : DragonConcrete.check 889 890 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root889_2

theorem root889_4 : DragonConcrete.check 889 890 1000 4 "100200000" = true := by decide +kernel
#print axioms root889_4
theorem root889_5 : DragonConcrete.check 889 890 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root889_5
theorem root890_0 : DragonConcrete.check 890 891 1000 0 "20000" = true := by decide +kernel
#print axioms root890_0
theorem root890_1 : DragonConcrete.check 890 891 1000 1 "20000" = true := by decide +kernel
#print axioms root890_1
theorem root890_2 : DragonConcrete.check 890 891 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root890_2

theorem root890_4 : DragonConcrete.check 890 891 1000 4 "100200000" = true := by decide +kernel
#print axioms root890_4
theorem root890_5 : DragonConcrete.check 890 891 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root890_5
theorem root891_0 : DragonConcrete.check 891 892 1000 0 "20000" = true := by decide +kernel
#print axioms root891_0
theorem root891_1 : DragonConcrete.check 891 892 1000 1 "20000" = true := by decide +kernel
#print axioms root891_1
theorem root891_2 : DragonConcrete.check 891 892 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root891_2

theorem root891_4 : DragonConcrete.check 891 892 1000 4 "100200000" = true := by decide +kernel
#print axioms root891_4
theorem root891_5 : DragonConcrete.check 891 892 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root891_5
theorem root892_0 : DragonConcrete.check 892 893 1000 0 "20000" = true := by decide +kernel
#print axioms root892_0
theorem root892_1 : DragonConcrete.check 892 893 1000 1 "20000" = true := by decide +kernel
#print axioms root892_1
theorem root892_2 : DragonConcrete.check 892 893 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root892_2

theorem root892_4 : DragonConcrete.check 892 893 1000 4 "100200000" = true := by decide +kernel
#print axioms root892_4
theorem root892_5 : DragonConcrete.check 892 893 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root892_5
theorem root893_0 : DragonConcrete.check 893 894 1000 0 "20000" = true := by decide +kernel
#print axioms root893_0
theorem root893_1 : DragonConcrete.check 893 894 1000 1 "20000" = true := by decide +kernel
#print axioms root893_1
theorem root893_2 : DragonConcrete.check 893 894 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root893_2

theorem root893_4 : DragonConcrete.check 893 894 1000 4 "100200000" = true := by decide +kernel
#print axioms root893_4
theorem root893_5 : DragonConcrete.check 893 894 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root893_5
theorem root894_0 : DragonConcrete.check 894 895 1000 0 "20000" = true := by decide +kernel
#print axioms root894_0
theorem root894_1 : DragonConcrete.check 894 895 1000 1 "20000" = true := by decide +kernel
#print axioms root894_1
theorem root894_2 : DragonConcrete.check 894 895 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root894_2

theorem root894_4 : DragonConcrete.check 894 895 1000 4 "100200000" = true := by decide +kernel
#print axioms root894_4
theorem root894_5 : DragonConcrete.check 894 895 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root894_5
theorem root895_0 : DragonConcrete.check 895 896 1000 0 "20000" = true := by decide +kernel
#print axioms root895_0
theorem root895_1 : DragonConcrete.check 895 896 1000 1 "20000" = true := by decide +kernel
#print axioms root895_1
theorem root895_2 : DragonConcrete.check 895 896 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root895_2

theorem root895_4 : DragonConcrete.check 895 896 1000 4 "100200000" = true := by decide +kernel
#print axioms root895_4
theorem root895_5 : DragonConcrete.check 895 896 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root895_5
theorem root896_0 : DragonConcrete.check 896 897 1000 0 "20000" = true := by decide +kernel
#print axioms root896_0
theorem root896_1 : DragonConcrete.check 896 897 1000 1 "20000" = true := by decide +kernel
#print axioms root896_1
theorem root896_2 : DragonConcrete.check 896 897 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root896_2

theorem root896_4 : DragonConcrete.check 896 897 1000 4 "100200000" = true := by decide +kernel
#print axioms root896_4
theorem root896_5 : DragonConcrete.check 896 897 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root896_5
theorem root897_0 : DragonConcrete.check 897 898 1000 0 "20000" = true := by decide +kernel
#print axioms root897_0
theorem root897_1 : DragonConcrete.check 897 898 1000 1 "20000" = true := by decide +kernel
#print axioms root897_1
theorem root897_2 : DragonConcrete.check 897 898 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root897_2

theorem root897_4 : DragonConcrete.check 897 898 1000 4 "100200000" = true := by decide +kernel
#print axioms root897_4
theorem root897_5 : DragonConcrete.check 897 898 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root897_5
theorem root898_0 : DragonConcrete.check 898 899 1000 0 "20000" = true := by decide +kernel
#print axioms root898_0
theorem root898_1 : DragonConcrete.check 898 899 1000 1 "20000" = true := by decide +kernel
#print axioms root898_1
theorem root898_2 : DragonConcrete.check 898 899 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root898_2

theorem root898_4 : DragonConcrete.check 898 899 1000 4 "100200000" = true := by decide +kernel
#print axioms root898_4
theorem root898_5 : DragonConcrete.check 898 899 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root898_5
theorem root899_0 : DragonConcrete.check 899 900 1000 0 "20000" = true := by decide +kernel
#print axioms root899_0
theorem root899_1 : DragonConcrete.check 899 900 1000 1 "20000" = true := by decide +kernel
#print axioms root899_1
theorem root899_2 : DragonConcrete.check 899 900 1000 2 "101100200000020000000" = true := by decide +kernel
#print axioms root899_2

theorem root899_4 : DragonConcrete.check 899 900 1000 4 "100200000" = true := by decide +kernel
#print axioms root899_4
theorem root899_5 : DragonConcrete.check 899 900 1000 5 "3002000020000" = true := by decide +kernel
#print axioms root899_5

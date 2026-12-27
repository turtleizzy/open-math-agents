import Dec26RemRamified
import Dec26CuspTest

/-! A cubic correction suffices for arbitrary prescribed values off the
branch divisor. All represented levels admit such interpolation. -/
namespace ThreeCubesResearch.CuspRem
open Polynomial SumOfThreeCubes

theorem isotropic (M s c : ℚ) :
    second M (1-2*s^2*c) (s*c) c s=s-2*c*(s^3-M) ∧
    third M (1-2*s^2*c) (s*c) c s=s-3*c*(s^3-M)+4*s*c^3*(s^3-M)^2 := by
  unfold second third
  constructor <;> ring

def Interpolates (M s d z : ℚ) (D Z : ℚ[X]) : Prop :=
  D.natDegree≤3 ∧ Z.natDegree≤2 ∧
  X^3-C M ∣ 3*X*D^2+4*Z^3 ∧ D.eval s=d ∧ Z.eval s=z

theorem interpolate (M s d z : ℚ) (hs : s^3≠M) :
    ∃ D Z, Interpolates M s d z D Z := by
  let F := s^3-M
  have hn : F≠0 := sub_ne_zero.mpr hs
  let c := (z+3*s)/(6*F)
  let a := 1-2*s^2*c
  let b := s*c
  let u := (d-6*third M a b c s)/F
  have h1 : c*(6*F)=z+3*s := div_mul_cancel₀ _ (by positivity)
  have h2 : u*F=d-6*third M a b c s := div_mul_cancel₀ _ hn
  refine ⟨Dpoly M a b c+C u*(X^3-C M),Zpoly M a b c,?_,Zdeg ..,?_,?_,?_⟩
  · unfold Dpoly third
    compute_degree!
  · exact cusp (C M) (C a) (C b) (C c) X (C u)
  · simp only [eval_add,Deval,eval_mul,eval_sub,eval_pow,eval_X,eval_C]
    unfold F at h2
    linear_combination h2
  · rw [Zeval]
    change -3*second M (1-2*s^2*c) (s*c) c s=z
    rw [(isotropic ..).1]
    unfold F at h1
    linear_combination h1

theorem sharp {n x y z : ℤ} (h : 3∣n) (hh : ¬9∣n)
    (e : n=x^3+y^3+z^3) :
    ∃ D Z, Interpolates (4*(n:ℚ)) ((x+y:ℤ):ℚ) ((x-y:ℤ):ℚ) z D Z ∧ D.natDegree=3 := by
  have hc := no_cuberoot (M:=4*n) (by omega) (by omega)
  push_cast at hc
  obtain ⟨D,Z,hi⟩ := interpolate (4*(n:ℚ)) ((x+y:ℤ):ℚ) ((x-y:ℤ):ℚ) z (hc _)
  refine ⟨D,Z,hi,?_⟩
  obtain ⟨ha,hb,hd,hd',hz⟩ := hi
  have he : ¬D.natDegree≤2 := fun hq => no_two_quadratics h hh e hq hb hd hd' hz
  omega

def Condition (n : ℤ) : Prop :=
  ∃ (s x : ℤ) (D Z : ℚ[X]), s≠0 ∧ s^3≠4*n ∧
    D.natDegree≤3 ∧ Z.natDegree≤2 ∧
    X^3-C (4*(n:ℚ)) ∣ 3*X*D^2+4*Z^3 ∧
    (s:ℚ)^3-4*n+3*s*(D.eval (s:ℚ))^2+4*(Z.eval (s:ℚ))^3=0 ∧
    D.eval (s:ℚ)=2*x-s

theorem test (n : ℤ) : IsSumOfThreeCubes n ↔ Condition n := by
  constructor
  · intro h
    obtain ⟨s,F,G,c,q,k,u,hs,hf,hg,hk,ef,_,_,e,_,_,eq,x,hx⟩ :=
      CuspIndex.make h 0
    have hm : s^3≠4*n := sub_ne_zero.mp (ef ▸ mul_ne_zero hf hg)
    have ht : (s:ℚ)^3≠4*n := by exact_mod_cast hm
    let z := F*k-q
    have hn : n=x^3+(s-x)^3+z^3 := CuspIndex.solve hs hk ef e eq hx
    obtain ⟨D,Z,ha,hb,hp,hd,hz⟩ := interpolate (4*n) s (2*x-s) z ht
    refine ⟨s,x,D,Z,hs,hm,ha,hb,hp,?_,hd⟩
    rw [hd,hz]
    have hs' : (n:ℚ)=x^3+((s:ℚ)-x)^3+z^3 := by exact_mod_cast hn
    linear_combination -4*hs'
  · rintro ⟨s,x,D,Z,_,_,_,_,_,e,h⟩
    rw [h] at e
    obtain ⟨z,hz⟩ := GUCovariant.quarter_cube (q:=Z.eval (s:ℚ))
      (a:=4*(n-x^3-(s-x)^3)) (by push_cast; linear_combination e)
    rw [hz] at e
    have he : (n:ℚ)=x^3+((s:ℚ)-x)^3+z^3 := by linear_combination -e/4
    exact ⟨x,s-x,z,by exact_mod_cast he⟩

#print axioms interpolate
#print axioms sharp
#print axioms test

end ThreeCubesResearch.CuspRem

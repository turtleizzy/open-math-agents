import TotalSumSpectralStrip
import PairSumFibers

/-! Local input at the finitely many small primes for the moving total-sum
planes. The signed unit cube computation covers 0 modulo 9 as well. -/
namespace ThreeCubesResearch.TotalSumLocalSeeds
open TotalSumSpectralStrip Polynomial

def smallSeed (r : ℕ) : ℤ × ℤ × ℤ :=
  match r%9 with
  | 0 => (1,-1,0)
  | 1 => (-1,4,1)
  | 2 => (1,1,0)
  | 3 => (1,4,1)
  | 6 => (-1,-4,-1)
  | 7 => (-1,-1,0)
  | _ => (1,-4,-1)

def wildSeed (r : ℕ) : ℤ × ℤ × ℤ :=
  let (sign,b,c) := smallSeed r
  let t := ((sign*((r:ℤ)-b^3-c^3)-1)/9)%81
  let step (k : ℤ) := (t-3*k^2-3*k^3)%81
  (sign*(1+3*step (step (step t))),b,c)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem table : ∀ r : Fin 729, r.val%9≠4 → r.val%9≠5 →
    let (a,b,c) := wildSeed r.val
    (a^3+b^3+c^3-(r.val:ℤ))%729=0 ∧ (3*(b^2-c^2))%27≠0 := by
  decide +kernel

theorem small_primes :
    (∀ n : ZMod 2, ∃ a b c : ZMod 2, a^3+b^3+c^3=n ∧ b^2≠c^2) ∧
    (∀ n : ZMod 5, ∃ a b c : ZMod 5, a^3+b^3+c^3=n ∧ b^2≠c^2) ∧
    (∀ n : ZMod 7, ∃ a b c : ZMod 7, a^3+b^3+c^3=n ∧ b^2≠c^2) := by
  decide +kernel

def smooth (p : ℕ) (s n : ZMod p) := ∃ x y : ZMod p,
  cubic s x y=n ∧ (x^2≠(s-x-y)^2 ∨ y^2≠(s-x-y)^2)

instance (p : ℕ) [NeZero p] (s n : ZMod p) : Decidable (smooth p s n) := by
  unfold smooth
  infer_instance

theorem uniform_small :
    (∀ n : ZMod 2, smooth 2 n n) ∧
    (∀ n : ZMod 5, smooth 5 0 n) ∧
    (∀ n : ZMod 7, smooth 7 1 n) := by
  decide +kernel

theorem wild_lift (s a b n : ℤ) (hz : 729∣cubic s a b-n)
    (hu : ¬27∣3*(b^2-(s-a-b)^2)) :
    ∃ y : ℤ_[3], cubic (s:ℤ_[3]) a y=n := by
  let f : ℤ[X] := C (a^3-n)+X^3+(C (s-a)-X)^3
  have ev : f.eval b=cubic s a b-n := by simp [f,cubic];ring
  have de : f.derivative.eval b=3*(b^2-(s-a-b)^2) := by
    simp [f,derivative_pow,derivative_sub];ring
  have cv (P : ℤ[X]) : P.aeval (b:ℤ_[3])=((P.eval b:ℤ):ℤ_[3]) :=
    Polynomial.eval₂_hom (Int.castRingHom ℤ_[3]) b
  have hv : ‖f.aeval (b:ℤ_[3])‖ ≤ (3:ℝ)^(-(6:ℕ):ℤ) := by
    rw [cv,ev]
    exact PadicInt.norm_int_le_pow_iff_dvd.mpr (by simpa using hz)
  have hd : (3:ℝ)^(-(3:ℕ):ℤ)<‖f.derivative.aeval (b:ℤ_[3])‖ := by
    rw [cv,de]
    exact lt_of_not_ge (fun h => hu (by simpa using PadicInt.norm_int_le_pow_iff_dvd.mp h))
  have h := hensels_lemma (F:=f) (a:=(b:ℤ_[3])) (by
    norm_num at hv hd
    have hl : 0<‖f.derivative.aeval (b:ℤ_[3])‖+(1:ℝ)/27 := by positivity
    nlinarith [mul_pos (sub_pos.mpr hd) hl])
  obtain ⟨t,ht,_⟩ := h
  exact ⟨t,by simp [f,cubic] at ht ⊢;linear_combination ht⟩

private theorem quadratic_lift (a b c : ℤ) (ha : (a:ZMod 3)=0) (hb : (b:ZMod 3)≠0) :
    ∃ t : ℤ_[3], (a:ℤ_[3])*t^2+b*t+c=0 := by
  let z : ZMod 3 := -(c:ZMod 3)/(b:ZMod 3)
  let r : ℤ := z.val
  have hr : (r:ZMod 3)=z := by simp [r]
  let f : ℤ[X] := C a*X^2+C b*X+C c
  have fv : ((f.eval r:ℤ):ZMod 3)=0 := by
    simp [f,hr,ha,z];field_simp;ring
  have fd : f.derivative.eval r=2*a*r+b := by simp [f,derivative_mul];ring
  obtain ⟨t,e,_⟩ := PairSumFibers.hensel_simple f r fv (by rw [fd];push_cast; simp [ha,hb])
  exact ⟨t,by simpa [f] using e⟩

theorem mixed_lift (a b c n k : ℤ) (val : a^3+b^3+c^3-n=9*k)
    (slope : ((b^2-c^2:ℤ):ZMod 3)≠0) :
    ∃ y : ℤ_[3], cubic ((a+b+c:ℤ):ℤ_[3]) a y=n := by
  obtain ⟨t,e⟩ := quadratic_lift (3*(b+c)) (b^2-c^2) k (by push_cast; simp [show (3:ZMod 3)=0 by decide]) slope
  refine ⟨b+3*t,?_⟩
  have v : (a:ℤ_[3])^3+b^3+c^3-n=9*k := by exact_mod_cast val
  unfold cubic;push_cast at *;linear_combination v+9*e

theorem unit_lift (a b c n k j : ℤ) (val : a^3+b^3+c^3-n=81*k)
    (dif : b-c=3*j) (slope : (((b+c)*j:ℤ):ZMod 3)≠0) :
    ∃ y : ℤ_[3], cubic ((a+b+c:ℤ):ℤ_[3]) a y=n := by
  obtain ⟨t,e⟩ := quadratic_lift (3*(b+c)) ((b+c)*j) k (by push_cast; simp [show (3:ZMod 3)=0 by decide]) slope
  refine ⟨b+9*t,?_⟩
  have v : (a:ℤ_[3])^3+b^3+c^3-n=81*k := by exact_mod_cast val
  have D : (b:ℤ_[3])-c=3*j := by exact_mod_cast dif
  unfold cubic;push_cast at *;linear_combination v+81*e+27*(b+c)*t*D

theorem nine_plane (s n : ℤ) (hs : 3∣s) (hn : 9∣n) :
    ∃ y : ℤ_[3], cubic (s:ℤ_[3]) 1 y=n := by
  obtain ⟨s,rfl⟩ := hs
  obtain ⟨n,rfl⟩ := hn
  simpa using mixed_lift 1 (-1) (3*s) (9*n) (3*s^3-n) (by ring)
    (by push_cast; rw [show (3:ZMod 3)=0 by decide];norm_num)

theorem singular_product {K : Type*} [CommRing K] (s x y : K) :
    cubic s x y-s^3= -3*(x+y)*(s-x)*(s-y) := by unfold cubic;ring

theorem transformed {K : Type*} [CommRing K] (a b c s k : K)
    (sum : a+b+c=2*s) (prod : a*b*c=k) :
    (a*(b-c))^2=a^2*(a-2*s)^2-4*k*a := by
  linear_combination (a^2*(b+c-a+2*s))*sum-4*a*prod

end ThreeCubesResearch.TotalSumLocalSeeds
#print axioms ThreeCubesResearch.TotalSumLocalSeeds.table
#print axioms ThreeCubesResearch.TotalSumLocalSeeds.small_primes
#print axioms ThreeCubesResearch.TotalSumLocalSeeds.wild_lift
#print axioms ThreeCubesResearch.TotalSumLocalSeeds.singular_product
#print axioms ThreeCubesResearch.TotalSumLocalSeeds.transformed
#print axioms ThreeCubesResearch.TotalSumLocalSeeds.uniform_small
#print axioms ThreeCubesResearch.TotalSumLocalSeeds.mixed_lift
#print axioms ThreeCubesResearch.TotalSumLocalSeeds.unit_lift
#print axioms ThreeCubesResearch.TotalSumLocalSeeds.nine_plane

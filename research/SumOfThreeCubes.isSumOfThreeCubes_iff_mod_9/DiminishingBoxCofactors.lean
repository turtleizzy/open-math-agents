import SplitPrimeSpectral
import SplitPrimePairZero
import SplitPrimeFourierCounts
import InertPrimeCancellation

/-! The finite-field sieve densities and scale comparisons for short intervals. -/
namespace ThreeCubesResearch.DiminishingBoxCofactors
open SplitPrimeFourier

def pair (p : ℕ) [NeZero p] (A : ZMod p) : ℕ :=
  ∑ v : ZMod p × ZMod p, if v.1^3+v.2^3+A^3=0 then 1 else 0

theorem pair_unit {p : ℕ} [Fact p.Prime] (A : ZMod p) (hA : A ≠ 0) :
    pair p A = pair p 1 := by
  let e := (Units.mk0 A hA).mulLeft
  let E := e.prodCongr e
  apply (Fintype.sum_equiv E
    (fun v : ZMod p × ZMod p => if v.1^3+v.2^3+1^3=0 then 1 else 0 : _ → ℕ)
    (fun v : ZMod p × ZMod p => if v.1^3+v.2^3+A^3=0 then 1 else 0 : _ → ℕ) ?_).symm
  intro v
  change (if v.1^3+v.2^3+1^3=0 then 1 else 0) =
    (if (A*v.1)^3+(A*v.2)^3+A^3=0 then 1 else 0)
  have scale : (A*v.1)^3+(A*v.2)^3+A^3=A^3*(v.1^3+v.2^3+1^3) := by ring
  simp [scale,hA]

theorem zero_cone {p : ℕ} [Fact p.Prime] :
    triple p 0=pairZero p+(p-1)*pair p 1 := by
  unfold triple pointCount
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change ∑ A : ZMod p, pair p A=_
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
  have H : ∑ A ∈ Finset.univ.erase (0 : ZMod p), pair p A =
      ∑ _A ∈ Finset.univ.erase (0 : ZMod p), pair p 1 := by
    apply Finset.sum_congr rfl
    exact fun A h => pair_unit A (Finset.ne_of_mem_erase h)
  have h0 : pair p 0=pairZero p := by simp [pair, pairZero,pointCount]
  simp [H,h0,Finset.card_erase_of_mem,ZMod.card,add_comm]

theorem split_density {p : ℕ} [Fact p.Prime] (hs : p%3=1) (A : ZMod p) (hA : A≠0) :
    ((pair p A:ℝ)-((p:ℝ)-2))^2 ≤ 4*(p:ℝ) := by
  have pp := (Fact.out (p:=p.Prime)).one_lt
  have hp : 1 < (p:ℝ) := by exact_mod_cast pp
  have z := zero_cone (p:=p)
  have z0 := SplitPrimePairZero.pair_zero hs
  obtain ⟨d,bd,spec⟩ := SplitPrimeSpectral.spectrum hs z0
  have tri := SplitPrimeFourierCounts.formula d spec 0
  have rz : roots p 0=1 := by simp [roots,pointCount]
  rw [rz,if_pos rfl] at tri
  rw [z,z0] at tri
  push_cast [Nat.cast_sub pp.le] at tri
  have cancel : ((p:ℝ)-1)*((pair p 1:ℝ)-((p:ℝ)-2)-d)=0 := by linear_combination tri
  have dd := (mul_eq_zero.mp cancel).resolve_left (sub_ne_zero.mpr hp.ne')
  rw [pair_unit A hA]
  convert bd using 2
  linarith

theorem inert_density {p : ℕ} [Fact p.Prime] (hs : p%3=2) (A : ZMod p) :
    pair p A=p := by
  have cb := InertPrimeCancellation.cube_bijective hs
  unfold pair
  rw [Fintype.sum_prod_type]
  have h (x : ZMod p) :
      (∑ y : ZMod p, if x^3+y^3+A^3=0 then 1 else 0 : ℕ)=1 := by
    obtain ⟨y,hy⟩ := cb.2 (-(A^3+x^3))
    have cond (z : ZMod p) : x^3+z^3+A^3=0 ↔ z=y := by
      constructor
      · intro e; apply cb.1; linear_combination e-hy
      · rintro rfl; linear_combination hy
    simp [cond]
  simp [h,ZMod.card]

theorem square_tail_exponents {θ : ℝ} (h : 2/3 < θ) :
    11*θ/20 < 2*θ/3 ∧ 1-9*θ/10 < 2*θ/3 ∧ θ/3 < 9*θ/20 ∧ 0 < θ/10 := by
  constructor <;> repeat' first | constructor | linarith

/-- A small loss in the largest cube's scale still leaves room for the cubic sieve. -/
theorem cube_range {θ : ℝ} (h : 5/9 < θ) :
    ∃ η : ℝ, 0<η ∧
      let y := 2/9+η/3
      let w := θ-2*y
      0<w ∧ θ-2*w<θ-y ∧ 1/3<θ-y ∧ 4*y/3<θ-y ∧ 1<18*w/2 := by
  refine ⟨(θ-5/9)/10, by linarith, ?_⟩
  dsimp
  constructor <;> repeat' first | constructor | linarith

theorem square_roughness {θ : ℝ} (h : 2/3 < θ) :
    ∃ s : ℝ, 0<s ∧ s<1/2 ∧ 1<9*s*θ/3 := by
  have pos : 0 < θ := by linarith
  refine ⟨(1/2+1/(3*θ))/2, by positivity, ?_, ?_⟩
  · have b : 1/(3*θ) < 1/2 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    linarith
  · field_simp
    nlinarith

theorem common_coordinate (a b c d t : ℤ) :
    (t^3+c^3+d^3)-(t^3+(-a)^3+(-b)^3)=a^3+b^3+c^3+d^3 := by ring

/-- If every pairing contains an opposite pair, the level is a cube or twice a cube. -/
theorem matching_exception (a b c d : ℤ)
    (h₁ : a^3+b^3=0 ∨ c^3+d^3=0) (h₂ : a^3+c^3=0 ∨ b^3+d^3=0)
    (h₃ : a^3+d^3=0 ∨ b^3+c^3=0) :
    ∃ s : ℤ, a^3+b^3+c^3+d^3=s^3 ∨ a^3+b^3+c^3+d^3=2*s^3 := by
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;>
    first
    | exact ⟨a,Or.inl (by omega)⟩
    | exact ⟨b,Or.inl (by omega)⟩
    | exact ⟨c,Or.inl (by omega)⟩
    | exact ⟨d,Or.inl (by omega)⟩
    | exact ⟨a,Or.inr (by omega)⟩
    | exact ⟨b,Or.inr (by omega)⟩

theorem positive_gap (u v Y n : ℤ) (h : 6*Y=u^3-v^3-n) :
    u^3+2*Y^3-(v^3+(Y-1)^3+(Y+1)^3)=n := by linear_combination -h

#print axioms matching_exception
#print axioms positive_gap
#print axioms pair_unit
#print axioms zero_cone
#print axioms split_density
#print axioms inert_density
#print axioms square_tail_exponents
#print axioms cube_range
#print axioms square_roughness
#print axioms common_coordinate

end ThreeCubesResearch.DiminishingBoxCofactors

import Dec29RadixCore

/-! All sufficiently late steps lie in the tangent plane over each completion of the base. -/
namespace ThreeCubesResearch.Radix

open Filter
variable {q p : ℕ} [Fact p.Prime] (x y z : Digits q) (hp : p ∣ q) (hq : q ≠ 0)
include hq in
theorem tangent_mod {n : ℤ} (acc : Accurate x y z n) (r : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      PadicInt.toZModPow (p:=p) r (3*((x.step j:ℤ_[p])*(x.lim hp)^2+(y.step j:ℤ_[p])*(y.lim hp)^2+(z.step j:ℤ_[p])*(z.lim hp)^2)) = 0 := by
  obtain ⟨M,hM⟩ := acc r
  apply eventually_atTop.mpr
  refine ⟨max r M,?_⟩
  intro j hj
  obtain ⟨hr,hm⟩ := max_le_iff.mp hj
  have k := hM (j+1) (by omega)
  rw [x.next,y.next,z.next] at k
  have d := tangent_dvd hq _ _ _ _ _ _ n hr (hM j hm) k
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^r)).mpr (by simpa using (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hp) r).trans d)
  simp only [map_mul,map_add,map_pow,map_intCast,map_ofNat,x.read hp hr,y.read hp hr,z.read hp hr]
  push_cast at eq
  exact eq

include hq in
/-- The entries of the digits are bounded, so a congruence at
arbitrary precision for all late digits forces an exact equality. -/
theorem tangent {n : ℤ} (acc : Accurate x y z n) :
    ∃ J : ℕ, ∀ j ≥ J, (x.step j:ℤ_[p])*(x.lim hp)^2+(y.step j:ℤ_[p])*(y.lim hp)^2+(z.step j:ℤ_[p])*(z.lim hp)^2=0 := by
  let S (d : Digits q) := Finset.Icc (-d.bound) d.bound
  have all : ∀ᶠ j : ℕ in atTop, ∀ a ∈ S x, ∀ b ∈ S y, ∀ c ∈ S z,
      x.step j=a → y.step j=b → z.step j=c →
      a*(x.lim hp)^2+b*(y.lim hp)^2+c*(z.lim hp)^2=0 := by
    simp only [Finset.eventually_all]
    intro a _ b _ c _
    by_cases h : 3*(a*(x.lim hp)^2+b*(y.lim hp)^2+c*(z.lim hp)^2)=0
    · have d := (mul_eq_zero.mp h).resolve_left (by norm_num)
      exact Eventually.of_forall (fun _ _ _ _ => d)
    · rw [← PadicInt.ext_of_toZModPow] at h
      push Not at h
      obtain ⟨r,hr⟩ := h
      filter_upwards [tangent_mod x y z hp hq acc r] with j hj ha hb hc
      rw [ha,hb,hc] at hj
      exact (hr (by rw [map_zero]; exact hj)).elim
  apply eventually_atTop.mp
  filter_upwards [all] with j hj
  have mem (d : Digits q) : d.step j ∈ S d := Finset.mem_Icc.mpr (abs_le.mp (d.short j))
  exact hj _ (mem x) _ (mem y) _ (mem z) rfl rfl rfl

/-- An exact linear constraint on all future increments persists at the limit. -/
theorem affine (A B C : ℤ_[p]) (J : ℕ)
    (h : ∀ j ≥ J, A*x.step j+B*y.step j+C*z.step j=0) :
    A*(x.lim hp)+B*(y.lim hp)+C*(z.lim hp)=A*x.val J+B*y.val J+C*z.val J := by
  have stable (j : ℕ) (hj : J ≤ j) :
      A*x.val j+B*y.val j+C*z.val j=A*x.val J+B*y.val J+C*z.val J := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [x.next,y.next,z.next]
      push_cast
      linear_combination ih + (q:ℤ_[p])^j*h j hj
  apply PadicInt.ext_of_toZModPow.mp
  intro r
  let j := max r J
  have hr : r ≤ j := le_max_left _ _
  have eq := congrArg (PadicInt.toZModPow r) (stable j (le_max_right _ _))
  simp only [map_add,map_mul,map_intCast,x.read hp hr,y.read hp hr,z.read hp hr] at eq ⊢
  exact eq


#print axioms tangent_mod
#print axioms tangent
#print axioms affine

end ThreeCubesResearch.Radix

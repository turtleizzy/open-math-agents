import Dec28XSArithmetic

/-! A coherent sequence with arbitrarily many extra ternary digits has
a limit on the given cubic level. All sufficiently late digit changes
are tangent to that limit. -/
namespace ThreeCubesResearch.XS.Tri

open Filter

structure Ternary where
  val : ℕ → ℤ
  step : ℕ → ℤ
  short : ∀ j, |step j| ≤ 1
  centered : ∀ j, 2*|val j|<3^j
  next : ∀ j, val (j+1) = val j + 3^j*step j

variable (x y z : Ternary)

theorem Ternary.dvd (d : Ternary) (j : ℕ) : (↑(3:ℕ):ℤ)^j ∣ d.val (j+1)-d.val j := by
  exact ⟨d.step j, by rw [d.next]; push_cast; ring⟩

noncomputable def Ternary.lim (d : Ternary) : ℤ_[3] :=
  PadicInt.ofIntSeq d.val (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub d.val 3 d.dvd)

theorem Ternary.read (d : Ternary) {r j : ℕ} (hr : r ≤ j) :
    PadicInt.toZModPow r d.lim = d.val j := by
  rw [← PadicInt.cast_toZModPow r j hr]
  unfold Ternary.lim
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub d.val 3 d.dvd, ZMod.cast_intCast (pow_dvd_pow 3 hr)]

def Accurate (n : ℤ) : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ j ≥ M, (3:ℤ)^(j+r) ∣ x.val j^3+y.val j^3+z.val j^3-n

theorem value {n : ℤ} (acc : Accurate x y z n) :
    x.lim^3+y.lim^3+z.lim^3=n := by
  apply PadicInt.ext_of_toZModPow.mp
  intro r
  obtain ⟨M,hM⟩ := acc 0
  let j := max r M
  have hj : r ≤ j := le_max_left _ _
  have hd : (3:ℤ)^r ∣ x.val j^3+y.val j^3+z.val j^3-n :=
    (pow_dvd_pow _ hj).trans (hM j (le_max_right _ _))
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3^r)).mpr (by simpa using hd)
  simp only [map_add,map_pow,map_intCast,x.read hj,y.read hj,z.read hj]
  push_cast at eq
  exact sub_eq_zero.mp eq

/-- Cancellation of the common factor in one Taylor step. -/
theorem tangent_dvd (a b c U V W n : ℤ) {r j : ℕ} (hr : r≤j)
    (h : (3:ℤ)^(j+r) ∣ U^3+V^3+W^3-n)
    (k : (3:ℤ)^(j+1+r) ∣
      (U+3^j*a)^3+(V+3^j*b)^3+(W+3^j*c)^3-n) :
    (3:ℤ)^r ∣ 3*(a*U^2+b*V^2+c*W^2) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  have main : 3*(a*U^2+b*V^2+c*W^2) =
      3^r*(3*t-s) - 3^j*(3*(a^2*U+b^2*V+c^2*W)+3^j*(a^3+b^3+c^3)) := by
    apply mul_left_cancel₀ (pow_ne_zero j (by decide : (3:ℤ)≠0))
    rw [pow_add] at hs
    rw [pow_add,pow_succ] at ht
    linear_combination ht - hs
  rw [main]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ hr) _)

theorem tangent_mod {n : ℤ} (acc : Accurate x y z n) (r : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      PadicInt.toZModPow (p:=3) r (3*((x.step j:ℤ_[3])*x.lim^2+(y.step j:ℤ_[3])*y.lim^2+(z.step j:ℤ_[3])*z.lim^2)) = 0 := by
  obtain ⟨M,hM⟩ := acc r
  apply eventually_atTop.mpr
  refine ⟨max r M,?_⟩
  intro j hj
  obtain ⟨hr,hm⟩ := max_le_iff.mp hj
  have k := hM (j+1) (by omega)
  rw [x.next,y.next,z.next] at k
  have d := tangent_dvd _ _ _ _ _ _ n hr (hM j hm) k
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3^r)).mpr (by simpa using d)
  simp only [map_mul,map_add,map_pow,map_intCast,map_ofNat,x.read hr,y.read hr,z.read hr]
  push_cast at eq
  exact eq

/-- The entries of the digits are bounded, so a congruence at
arbitrary precision for all late digits forces an exact equality. -/
theorem tangent {n : ℤ} (acc : Accurate x y z n) :
    ∃ J : ℕ, ∀ j ≥ J, (x.step j:ℤ_[3])*x.lim^2+(y.step j:ℤ_[3])*y.lim^2+(z.step j:ℤ_[3])*z.lim^2=0 := by
  let S := Finset.Icc (-1:ℤ) 1
  have all : ∀ᶠ j : ℕ in atTop, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      x.step j=a → y.step j=b → z.step j=c →
      a*x.lim^2+b*y.lim^2+c*z.lim^2=0 := by
    simp only [Finset.eventually_all]
    intro a _ b _ c _
    by_cases h : 3*(a*x.lim^2+b*y.lim^2+c*z.lim^2)=0
    · have d := (mul_eq_zero.mp h).resolve_left (by norm_num)
      exact Eventually.of_forall (fun _ _ _ _ => d)
    · rw [← PadicInt.ext_of_toZModPow] at h
      push Not at h
      obtain ⟨r,hr⟩ := h
      filter_upwards [tangent_mod x y z acc r] with j hj ha hb hc
      rw [ha,hb,hc] at hj
      exact (hr (by rw [map_zero]; exact hj)).elim
  apply eventually_atTop.mp
  filter_upwards [all] with j hj
  have mem (d : Ternary) : d.step j ∈ S := Finset.mem_Icc.mpr (abs_le.mp (d.short j))
  exact hj _ (mem x) _ (mem y) _ (mem z) rfl rfl rfl

/-- An exact linear constraint on all future increments persists at the limit. -/
theorem affine (A B C : ℤ_[3]) (J : ℕ)
    (h : ∀ j ≥ J, A*x.step j+B*y.step j+C*z.step j=0) :
    A*x.lim+B*y.lim+C*z.lim=A*x.val J+B*y.val J+C*z.val J := by
  have stable (j : ℕ) (hj : J ≤ j) :
      A*x.val j+B*y.val j+C*z.val j=A*x.val J+B*y.val J+C*z.val J := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [x.next,y.next,z.next]
      push_cast
      linear_combination ih + (3:ℤ_[3])^j*h j hj
  apply PadicInt.ext_of_toZModPow.mp
  intro r
  let j := max r J
  have hr : r ≤ j := le_max_left _ _
  have eq := congrArg (PadicInt.toZModPow r) (stable j (le_max_right _ _))
  simp only [map_add,map_mul,map_intCast,x.read hr,y.read hr,z.read hr] at eq ⊢
  exact eq

#print axioms value
#print axioms tangent
#print axioms affine
end ThreeCubesResearch.XS.Tri

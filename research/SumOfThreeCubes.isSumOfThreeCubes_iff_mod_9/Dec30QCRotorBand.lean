import Dec30QCRotorFinitude

/-! The two phases and their bound at each real scale. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


def Match (C r : ℝ) (u v : T) : Prop :=
  ∃ d : ℤ, |(d:ℝ)|^3 * r^2 ≤ C ∧ ‖u - d • v‖^3 ≤ C*r

def Test (P : Base) (C : ℝ) (x y : X) : Prop :=
  ∀ g : G, Match C (Real.exp (P.w g)) (x (-g)) (y g)

def Good (P : Base) (C : ℝ) (x : X) : Prop :=
  Law P x ∧ ∃ y, Law P y ∧ Test P C x y

omit ρ in
theorem Match.limit {C r : ℝ} {r' : ℕ → ℝ} {u v : T} {u' v' : ℕ → T}
    (hp : 0 < r) (hr : Tendsto r' atTop (𝓝 r))
    (hu : Tendsto u' atTop (𝓝 u)) (hv : Tendsto v' atTop (𝓝 v))
    (h : ∀ᶠ i in atTop, Match C (r' i) (u' i) (v' i)) :
    Match C r u v := by
  have h2 : 0 < r^2 / 2 := by positivity
  obtain ⟨N,hN⟩ := exists_int_gt (C / (r^2 / 2) + 1)
  have fr : ∃ᶠ i in atTop, ∃ d ∈ Finset.Icc (-N) N,
      |(d:ℝ)|^3 * (r' i)^2 ≤ C ∧ ‖u' i - d • v' i‖^3 ≤ C*r' i := by
    apply Eventually.frequently
    have ev := (hr.pow 2).eventually (lt_mem_nhds (half_lt_self (pow_pos hp 2)))
    filter_upwards [h,ev] with i hi he
    obtain ⟨d,hd,hv⟩ := hi
    have bound : |(d:ℝ)|^3 ≤ C / (r^2 / 2) :=
      (le_div_iff₀ h2).mpr ((mul_le_mul_of_nonneg_left
        (show r^2/2 < (r' i)^2 from he).le (by positivity)).trans hd)
    have e : |(d:ℝ)| ≤ N := by
      by_cases hle : |(d:ℝ)| ≤ 1
      · nlinarith [abs_nonneg (d:ℝ),pow_nonneg (abs_nonneg (d:ℝ)) 3]
      · have : |(d:ℝ)| ≤ |(d:ℝ)|^3 :=
          le_self_pow₀ (le_of_not_ge hle) (by decide)
        linarith
    refine ⟨d, Finset.mem_Icc.mpr (abs_le.mp ?_),hd,hv⟩
    exact_mod_cast e
  obtain ⟨d,_,freq⟩ := (frequently_exists_finset _).mp fr
  exact ⟨d,le_of_tendsto_of_tendsto_of_frequently
      ((hr.pow 2).const_mul _) tendsto_const_nhds (freq.mono fun _ hi => hi.1),
    le_of_tendsto_of_tendsto_of_frequently
      ((hu.sub (hv.const_smul d)).norm.pow 3) (hr.const_mul C) (freq.mono fun _ hi => hi.2)⟩

theorem Test.limit {C : ℝ} {u v : ℕ → X}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (h : ∀ g : G, ∀ᶠ i in atTop, Match C (Real.exp (P.w g)) (u i (-g)) (v i g)) :
    Test P C x y := fun g =>
  Match.limit (Real.exp_pos _) tendsto_const_nhds (tendsto_pi_nhds.mp hu _)
    (tendsto_pi_nhds.mp hv _) (h g)

theorem Test.slide {C : ℝ} {u v : ℕ → X} {s : ℕ → G}
    (hu : Tendsto (fun i => sh (s i) (u i)) atTop (𝓝 x))
    (hv : Tendsto (fun i => sh (-(s i)) (v i)) atTop (𝓝 y))
    (hs : Tendsto (fun i => P.w (s i)) atTop (𝓝 0))
    (h : ∀ i, Test P C (u i) (v i)) : Test P C x y := by
  intro g
  have hr : Tendsto (fun i => Real.exp (P.w (g-s i))) atTop (𝓝 (Real.exp (P.w g))) := by
    simpa [map_sub] using (tendsto_const_nhds (x:=P.w g) |>.sub hs).rexp
  apply Match.limit (Real.exp_pos _) hr
    (tendsto_pi_nhds.mp hu (-g)) (tendsto_pi_nhds.mp hv g)
  refine Eventually.of_forall fun i => ?_
  simpa [sh,sub_eq_add_neg,add_comm] using h i (g-s i)

#print axioms Test.slide
#print axioms Match.limit

end
end Rotor

end ThreeCubesResearch.QC

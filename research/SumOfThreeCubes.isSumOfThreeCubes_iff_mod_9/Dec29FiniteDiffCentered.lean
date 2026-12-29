import Dec29FiniteDiffGap
import Dec29StationaryLift

/-! Centred roots of congruences along an arithmetic progression with an explicit margin. -/
namespace ThreeCubesResearch.FiniteDiff

variable {A B C G : ℤ} {N d l : ℕ}

theorem centered_root (ha : ¬(3:ℤ) ∣ A) (hb : (3:ℤ) ∣ B-A) (hn : 0 < N) :
    ∃ t : ℤ, (3:ℤ) ∣ t-1 ∧ (3:ℤ)^N ∣ B-A*t^2 ∧ 2*|t| ≤ 3^N := by
  have hu : (A:ZMod 3) ≠ 0 := by simpa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd] using ha
  obtain ⟨x,w,e,hx,_⟩ := Stationary.square hu 0 hb (by decide : (0:ℤ)<1) 0 N
  let Q := (3:ℤ)^N
  let y := x+Q/2
  let t := y%Q-Q/2
  have he : t = x-Q*(y/Q) := by
    unfold t
    rw [Int.emod_def]
    unfold y
    ring
  have hq : 0 < Q := by unfold Q; positivity
  refine ⟨t,?_,?_,?_⟩
  · rw [he,sub_right_comm]
    exact dvd_sub hx (dvd_mul_of_dvd_left (dvd_pow_self _ hn.ne') _)
  · refine ⟨3*w+A*(y/Q)*(x+t),?_⟩
    change B = _ + 3*Q*w at e
    change B-A*t^2 = Q*_
    rw [he]
    linear_combination e
  change 2*|y%Q-Q/2| ≤ Q
  have hz := Int.emod_nonneg y hq.ne'
  have ht := Int.emod_lt_of_pos y hq
  rw [←abs_of_pos (by decide : 0 < (2:ℤ)),←abs_mul,abs_le,abs_of_pos (by decide : 0 < (2:ℤ))]
  omega

theorem margin (hd : 2*d < l) (hg : 2^d*G ≤ (3:ℤ)^(l*d))
    (ha : ¬(3:ℤ) ∣ A) (hc : ¬(3:ℤ) ∣ C) (hb : (3:ℤ) ∣ B-A) :
    ∃ i : ℕ, i ≤ d ∧ ∃ t : ℤ, (3:ℤ) ∣ t-1 ∧
      (3:ℤ)^(l*(d+1)) ∣ B+3^l*C*i-A*t^2 ∧ 2*|t| +G ≤ 3^(l*(d+1)) := by
  let N := l*(d+1)
  have hl : 0 < l := by omega
  have hN : 0 < N := by unfold N; positivity
  let Q := (3:ℤ)^N
  have sol (i : ℕ) := centered_root ha (B:=B+3^l*C*i) (by
    rw [add_sub_right_comm]
    exact dvd_add hb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self _ hl.ne') _) _)) hN
  choose t ht et ct using sol
  let f : ℕ → Mod l d := fun i => (t i:Mod l d)
  let u : ℕ → ℤ := fun i => 2*t i - if 0 ≤ t i then Q else -Q
  have hu (i) : (u i:Mod l d) = 2*f i := by
    have hq : (Q : Mod l d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by unfold Q N; simp)
    unfold u f
    split <;> push_cast <;> rw [hq] <;> ring
  have he (i : ℕ) : (A:Mod l d) * (f i)^2 = B+3^l*C*i := by
    have eq : ((B+3^l*C*i-A*t i^2 : ℤ) : Mod l d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (et i))
    push_cast at eq
    exact (sub_eq_zero.mp eq).symm
  have es (i) : IsUnit ((A:Mod l d) * (f (i+1)+f i)) := by
    refine (unit_cast _ ha _).mul ?_
    unfold f
    rw [←Int.cast_add]
    have h₁ := ht i
    have h₂ := ht (i+1)
    exact unit_cast _ (by omega) _
  have ef (i) : IsUnit (f i) := unit_cast _ (by have := ht i; omega) _
  have hv := diff_gap hd (unit_cast _ ha _) (unit_cast _ hc _) he es ef u hu
  by_contra h
  have small (i : ℕ) (hi : i ≤ 0+d) : |u i| < G := by
    have hw : ¬ 2*|t i| +G ≤ Q := fun h' => h ⟨i,by omega,t i,ht i,et i,h'⟩
    have hc' : 2*|t i| ≤ Q := ct i
    unfold u
    rw [abs_lt]
    split <;> rename_i h0
    · rw [abs_of_nonneg h0] at hw hc'
      omega
    rw [abs_of_neg (not_le.mp h0)] at hw hc'
    omega
  exact (diff_bound u d 0 small).not_ge (hg.trans hv)

#print axioms centered_root
#print axioms margin

end ThreeCubesResearch.FiniteDiff

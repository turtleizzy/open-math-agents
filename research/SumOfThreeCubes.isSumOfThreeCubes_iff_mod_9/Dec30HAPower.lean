import Dec30HAProbeGap

/-! At every pole, one of the powers between exponents e and the ceiling of 3e/2 costs the full three-halves exponent. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y U V R : Vec} {t : ℤ}
variable {x : Anchor n} {p : ℕ}

theorem pole_cut (d : (p:ℤ) ∣ D) (v : 0 < p) (j : ℕ) : Cut D (p^j) 1 (p^j) :=
  ⟨one_mul _,Nat.one_pos,Nat.pow_pos v,⟨0,1,by simp⟩,j,by rw [Nat.cast_pow];exact pow_dvd_pow_of_dvd d _⟩

theorem hit_positive (s : Cut x.D q g B) (l : 1 < B) (v : Hit n x.points q X) :
    0 < sz X := by
  apply sz_pos
  intro z
  obtain ⟨p,h,u,b⟩ := pole_prime s l
  have d : (p:ℤ) ∣ q := by rw [←s.int_eq];exact dvd_mul_of_dvd_right b _
  have t := (d.trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans v.target
  have w : (p:ℤ) ∣ n := by simpa [z,cube] using t
  exact (Int.prime_iff_natAbs_prime.mpr (by simpa using h) : Prime (p:ℤ)).not_isUnit
    (x.good.unit.isUnit_of_dvd' u w)

theorem Anchor.power_sharp (x : Anchor n) (hp : 1 < p) (d : (p:ℤ) ∣ x.D) :
    ∃ C : ℤ, 0 < C ∧ ∀ e : ℕ, 0 < e → ∃ j, e ≤ j ∧ 2*j ≤ 3*e+1 ∧
      ∀ X, Hit n x.points (p^j) X → ((p:ℤ)^j)^3 ≤ C*sz X^2 := by
  obtain ⟨Z⟩ := probe n x.D x.A
  have c := Z.cap_pos x.good
  have v := Nat.zero_lt_of_lt hp
  have u : (1:ℤ) ≤ (p:ℤ) := by exact_mod_cast v
  let C := 16*Z.cap*(p:ℤ)^3
  refine ⟨C,by unfold C;positivity,?_⟩
  intro e l
  let k := (3*e+1)/2
  have ek : e ≤ k := by unfold k;omega
  have hk : 2*k ≤ 3*e+1 := by unfold k;omega
  by_contra! bad
  choose! X hit small using fun j (m : e ≤ j) (r : j ≤ k) => bad j m (by omega)
  have h (i j) (a : e ≤ i) (b : i ≤ j) (r : j ≤ k) (t : j ≤ i+1) :
      4*Z.cap*(1+sz (X j))^2 < ((p^i:ℕ):ℤ)*((p^i:ℕ):ℤ)^2 := by
    have f : 1 < p^j := one_lt_pow₀ hp (by omega)
    have w := hit_positive (pole_cut d v j) f (hit j (a.trans b) r)
    have z : (1+sz (X j))^2 ≤ 4*sz (X j)^2 := by nlinarith
    have y := mul_le_mul_of_nonneg_left z (show 0 ≤ C by unfold C;positivity)
    have g := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ u t) 3
    rw [pow_succ (p:ℤ) i,mul_pow] at g
    have j' := (small j (a.trans b) r).trans_le g
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 4*(p:ℤ)^3 by positivity)
    push_cast
    unfold C at *
    linarith only [y,j']
  have same (j : ℕ) (m : e ≤ j) (r : j ≤ k) : Z.read (X e) = Z.read (X j) := by
    induction j,m using Nat.le_induction with
    | base => rfl
    | succ j m ih =>
      refine (ih (by omega)).trans ?_
      exact Z.equal (pole_cut d v j) (hit j m (by omega))
        (Hit.down x.row (hit _ (by omega) r) (Nat.pow_pos v) (pow_dvd_pow _ (by omega)))
        (h j j m le_rfl (by omega) (by omega)) (h j (j+1) m (by omega) r le_rfl)
  have z := Z.dvd (pole_cut d v k) (hit k ek le_rfl)
  rw [←same k ek le_rfl] at z
  have t := (Int.le_of_dvd (Z.pos (pole_cut d v e) (hit e le_rfl ek)
    (one_lt_pow₀ hp (by omega))) z).trans (Z.upper x.good _)
  have g : ((p:ℤ)^e)^3 ≤ ((p:ℤ)^k)^2 := by
    rw [←pow_mul,←pow_mul]
    exact pow_le_pow_right₀ u (by unfold k;omega)
  have a := h e e le_rfl le_rfl ek (by omega)
  push_cast at t a
  have b := mul_nonneg c.le (sq_nonneg (1+sz (X e)))
  linarith only [g,a,b,t]

#print axioms Anchor.power_sharp

end
end ThreeCubesResearch.HA

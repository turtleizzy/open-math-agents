import Dec29BlockContact

/-! Dyadic control throughout and arbitrarily late large powers of each individual prime. -/
namespace ThreeCubesResearch.Block

open Stride XS

def Burst (s : Path) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ K : ℕ, ∃ j ≥ K, ∃ h : ℕ, 2^(j/4) ≤ p^h ∧ (p:ℤ)^h ∣ s.q j

structure Accurate (s : Path) (n : ℤ) (J : ℕ) : Prop where
  dyad : Rate s n 2 1 J
  size : ∀ j ≥ J, Width (4*j) (s.T j)
  precise : ∀ j ≥ J, s.q j^2 ∣ cube (s.T j)-n
  burst : Burst s

variable {s : Path} {n m : ℤ} {i j J : ℕ}

theorem Accurate.forward (a : Accurate s n J) (h : J≤ j) (l : j≤ i) : s.q j ∣ s.q i := by
  induction i, l using Nat.le_induction with
  | base => rfl
  | succ i t ih => exact ih.trans (a.dyad.chain _ (h.trans t))

theorem Accurate.tangent (a : Accurate s n J) (h : J≤ j) (d : m ∣ s.q j)
    (i : ℕ) (l : j≤ i) : m∣3*polar (s.step i) (s.T j) := by
  have r : m∣s.q i := d.trans (a.forward h l)
  have t : s.q i * m ∣ cube (s.T i)-n :=
    (mul_dvd_mul_left _ r).trans (by rw [←sq]; exact a.precise i (by omega))
  have b := a.dyad.chain i (h.trans l)
  have u : s.q i * m ∣ cube (s.T (i+1))-n :=
    (mul_dvd_mul b (r.trans b)).trans (by rw [←sq];exact a.precise _ (by omega))
  have w := dvd_sub u t
  rw [s.next,sub_sub_sub_cancel_right] at w
  have id (q : ℤ) (x y : Vec) :
      cube (x+q • y)-cube x = q*(3*polar y x+q*(3*polar x y+q*cube y)) := by
    simp [cube,polar];ring
  rw [id] at w
  have z := (dvd_add_left (dvd_mul_of_dvd_left r _)).mp
    ((mul_dvd_mul_iff_left (a.dyad.nz i (h.trans l))).mp w)
  exact (dvd_sub_right z).mp (Path.change _ _ _ (s.delta l
    (fun k g _ => d.trans (a.forward h g))))

theorem Accurate.setup (a : Accurate s n J) (hn : ¬Represented n) : ∃ L, Ready s n L := by
  obtain ⟨t,nt⟩ := height n
  let L := J+1000000000000*(t+1)
  have o : J≤ L := by unfold L;omega
  refine ⟨L,by unfold L;omega,fun h => hn ⟨0,0,0,by simp [h]⟩,
    fun j hj => nt.mono (by unfold L at *;omega),
    fun j _ e => hn ⟨s.T j 0,s.T j 1,s.T j 2,sub_eq_zero.mp e⟩,
    fun j hj => a.size j (o.trans hj),?_,?_,?_⟩
  · intro j hj
    simpa using a.dyad.width j (o.trans hj)
  · intro j hj
    have d : Deep j (s.q j) := by simpa [Deep] using a.dyad.power j (o.trans hj)
    unfold Deep
    rw [two_mul,pow_add,←sq]
    exact (pow_dvd_pow_of_dvd d 2).trans (a.precise _ (o.trans hj))
  · intro j hj k hk
    apply Deep.third_unit
    simpa [Deep] using a.dyad.contact (o.trans hj) hk

#print axioms Accurate.tangent
#print axioms Accurate.setup

end ThreeCubesResearch.Block

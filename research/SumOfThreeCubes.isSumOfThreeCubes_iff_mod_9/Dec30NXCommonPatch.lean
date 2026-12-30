import Dec30NXCommonRotate

/-! An integral family from supported factors and a single cube congruence. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U V : ι → Eis} {W : Eis}
variable {n m B S : ℤ}

theorem extra_good (l : (whole U).norm∣B)
    (v : ∀ i, Sync.Good B n (V i).norm) (w : Sync.Good B n W.norm) :
    Sync.Good B n (whole U*(whole V*W)).norm := by
  intro p hp i t
  have j := Nat.prime_iff_prime_int.mp hp
  rw [map_mul,map_mul,whole_norm V] at t
  rcases j.dvd_or_dvd t with b|b
  · exact (i (b.trans l)).elim
  rcases j.dvd_or_dvd b with d|d
  · obtain ⟨a,_,e⟩ := (j.dvd_finsetProd_iff _).mp d
    exact v a p hp i e
  exact w p hp i d

theorem patch {goal : ι → ℤ} (hb : B≠0) (t : 3*n∣B) (l : (whole U).norm∣B)
    (b : Bound B 2 S) (r : Bound B 1 (whole V*W).norm)
    (e : S^3 ≡ n-(whole U*(whole V*W)).norm [ZMOD B^25])
    (d : (1:ℤ) ≡ mark (whole U*(whole V*W)) [ZMOD B])
    (v : ∀ i, Sync.Good B n (V i).norm) (w : Sync.Good B n W.norm)
    (u : ∀ i, IsCoprime (V i).norm B)
    (a : ∀ i, Aim B (others U i*(whole V*W)) (goal i) (V i)) :
    Simultaneous n 1 B (fun i => (U i).norm) goal := by
  have h3 := (dvd_mul_right _ _).trans t
  obtain ⟨k,z,q,g,i⟩ := r.split
  have nz : z≠0 := fun h => r 3 Nat.prime_three h3 (by rw [q,h];simp)
  have p : (whole U).norm*k∣B^6 := by
    rw [pow_one] at g
    exact (mul_dvd_mul l g).trans (by rw [←sq];exact pow_dvd_pow _ (by decide))
  have j : (whole U*(whole V*W)).norm=(whole U).norm*k*z := by rw [map_mul,q,mul_assoc]
  intro L
  obtain ⟨A,x,f,_,y,o⟩ := Sync.patch₂ hb h3 ((dvd_mul_left _ _).trans t) (dvd_refl B)
    b.split ⟨_,_,j,p,i,nz⟩ e (extra_good l v w) L
  have c : EqE B (whole V*W) (whole V*(W*A)) := by
    simpa [mul_assoc] using f.mul_left (whole V*W)
  have s : x^3+(whole U*(whole V*(W*A))).norm=n := by
    rw [←mul_assoc (whole V),←mul_assoc (whole U),map_mul _ (whole U*_),y]
  exact ⟨x,o,⟨_,d.trans (c.mul_left _).mark',by simpa using s⟩,
    finish (goal:=goal) _ _ _ u (fun i => aim_transfer (a i) (EqE.refl _ _) (c.mul_left _)) s⟩

#print axioms patch

end Common

end ThreeCubesResearch.NX

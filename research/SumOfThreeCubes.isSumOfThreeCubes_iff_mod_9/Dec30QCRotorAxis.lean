import Dec30QCRotorShift

/-! A nonzero character trivial at the origin has a first nonzero prime digit. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


def bottom (N : ℕ) : G := fun _ => -(N:ℤ)

theorem low_at (a : G) : ∃ N, bottom N ≤ a := by
  obtain ⟨i,hi,h⟩ := (Finset.univ : Finset I).exists_min_image a Finset.univ_nonempty
  refine ⟨(-a i).toNat, fun j => le_trans ?_ (h j (Finset.mem_univ j))⟩
  dsimp [bottom]
  omega

theorem Law.vanish (hx : Law P x) (ha : x a = 0) (h : a ≤ b) : x b = 0 :=
  hx.congr (y:=0) (by intro a i; simp) h ha

theorem Law.negative (hx : Law P x) (hn : x ≠ 0) (h0 : x 0 = 0) :
    ∃ i n, x (Rotor.ax i (-(↑(n:ℕ):ℤ))) ≠ 0 := by
  obtain ⟨a,ha⟩ : ∃ a, x a ≠ 0 := Function.ne_iff.mp hn
  obtain ⟨N,hN⟩ := low_at a
  have hu : x (bottom N) ≠ 0 := fun e => ha (hx.vanish e hN)
  have hord : addOrderOf (x (bottom N)) ≠ 1 := by
    intro e
    exact hu (by simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq e)))
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hord
  have step (v : V) (h : x (bottom N + Rotor.up v) = 0) :
      ∃ i, r = P.p i ∧ v i ≠ 0 := by
    rw [hx.up, ← addOrderOf_dvd_iff_nsmul_eq_zero] at h
    obtain ⟨i,_,hi⟩ := (hr.prime.dvd_finsetProd_iff _).mp
      (show r ∣ ∏ i, P.p i ^ v i from hd.trans h)
    refine ⟨i,(Nat.prime_dvd_prime_iff_eq hr (P.prime i)).mp (hr.dvd_of_dvd_pow hi),?_⟩
    intro e
    rw [e,pow_zero] at hi
    exact hr.ne_one (Nat.eq_one_of_dvd_one hi)
  have he : bottom N + Rotor.up (fun _ => N) = 0 := by ext; simp [bottom,Rotor.up]
  obtain ⟨i,hi,_⟩ := step (fun _ => N) (he.symm ▸ h0)
  let v : V := fun j => if j = i then 0 else N
  have h1 : bottom N + Rotor.up v = Rotor.ax i (-(N:ℤ)) := by
    ext j
    by_cases e : j = i <;> simp [bottom,Rotor.up,v,Rotor.ax,e]
  refine ⟨i,N,?_⟩
  intro e
  obtain ⟨j,hj,hvj⟩ := step v (h1.symm ▸ e)
  have eql := P.inj (hj.symm.trans hi)
  exact hvj (by simp [v,eql])

theorem Law.first (hx : Law P x) (hn : x ≠ 0) (N : ℕ) (h0 : x (bottom N) = 0) :
    ∃ i d, N < d ∧ x (Rotor.ax i (-(↑(d:ℕ):ℤ))) ≠ 0 ∧
         x (Rotor.ax i (-(d:ℤ)+1)) = 0 := by
  classical
  obtain ⟨i,hi⟩ := hx.negative hn (hx.vanish h0 (by intro j; simp [bottom]))
  let d := Nat.find hi
  have hd : x (Rotor.ax i (-(d:ℤ))) ≠ 0 := Nat.find_spec hi
  have hd' : N < d := by
    by_contra! he
    apply hd
    apply hx.vanish h0
    intro j
    simp [bottom,Rotor.ax,Pi.single_apply]
    split <;> omega
  refine ⟨i,d,hd',hd,?_⟩
  have hh : d-1 < Nat.find hi := by change d-1 < d; omega
  have hf := not_ne_iff.mp (Nat.find_min hi hh)
  rw [show -((d-1:ℕ):ℤ) = -(d:ℤ)+1 by omega] at hf
  exact hf

#print axioms Law.first

end
end Rotor

end ThreeCubesResearch.QC

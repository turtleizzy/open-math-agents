import Dec28XSTriCrowd

/-! Every block of length 3^(2r+1) contains a target which cannot have
a nonstationary row from depth r at fixed surplus r+1. -/
namespace ThreeCubesResearch.XS.Tri.Six

theorem gap (A : ℤ) (r : ℕ) :
    ∃ i : Fin (3^(2*r+2)), ¬Encoded (A+27*(i.val:ℤ)) (r+2) := by
  by_contra! h
  unfold Encoded at h
  choose a c ha hc p q t using h
  let f := fun i : Fin (3^(2*r+2)) => (first (ha i),second (hc i))
  have inj : Function.Injective f := by
    intro i j e
    obtain ⟨u,v⟩ := Prod.mk.inj e
    have ab := same_first (ha i) (ha j) (by have := p i; have := p j; omega) u
    have cd := same_second (hc i) (hc j)
      (by have := q i; have := q j; omega) v
    have d := dvd_sub (t i) (t j)
    rw [ab,cd,show 2*(r+2)+1=3+(2*r+2) by omega,pow_add _ 3] at d
    have g : (3:ℤ)^(2*r+2)∣(j.val:ℤ)-i.val := by
      apply (mul_dvd_mul_iff_left (by decide : (3:ℤ)^3≠0)).mp
      convert! d using 1
      ring
    have b : (i.val:ℤ)<3^(2*r+2) := by exact_mod_cast i.isLt
    have z : (j.val:ℤ)<3^(2*r+2) := by exact_mod_cast j.isLt
    have eq := Exchange.divisibility g (abs_lt.mpr (by omega))
    exact Fin.ext (by omega)
  have count := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin,Fintype.card_prod] at count
  rw [←pow_add] at count
  exact (not_le.mpr (pow_lt_pow_right₀ (by decide : (1:ℕ)<3) (by omega : r+1+r<2*r+2))) count

theorem missing {r : ℕ} (hr : 2≤r) (A : ℤ) :
    ∃ n : ℤ, 27∣n+6 ∧ A≤n ∧ n<A+3^(2*r+1) ∧ ¬Paired n r r := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hr
  rw [show r=k+2 by omega]
  let b := (-(A+6))%27
  have l : 0≤b := Int.emod_nonneg _ (by decide)
  have u : b<27 := Int.emod_lt_of_pos _ (by decide)
  obtain ⟨i,g⟩ := gap (A+b) k
  have t : (i.val:ℤ)<3^(2*k+2) := by exact_mod_cast i.isLt
  have p : 27∣A+b+27*(i.val:ℤ)+6 := by unfold b; omega
  refine ⟨_,p,by omega,?_,fun h => g (h.encode p (by omega))⟩
  rw [show 2*(k+2)+1=3+(2*k+2) by omega,pow_add _ 3]
  norm_num
  omega

theorem absent {r : ℕ} (hr : 2≤r) (A : ℤ) :
    ∃ n : ℤ, A<n ∧ 27∣n+6 ∧ ¬Strong n r (r+1) := by
  obtain ⟨n,p,b,_,miss⟩ := missing hr (max (A+1) (3^(3*r)+1))
  refine ⟨n,by omega,p,?_⟩
  intro h
  obtain ⟨a,c,d,ha,hc,hd,e⟩ := ((paired_iff p hr hr).mp h).resolve_right miss
  have upper (x : ℤ) (hx : 2*|x|<3^r) : 8*x^3≤3^(3*r) := by
    have u := pow_le_pow_left₀ (by positivity) hx.le 3
    rw [Nat.mul_comm 3 r,pow_mul]
    rw [mul_pow,←abs_pow] at u
    norm_num only [show (2:ℤ)^3=8 by decide] at u
    linarith [le_abs_self (x^3)]
  have g : 3^(3*r)<n := by omega
  linarith [upper a ha,upper c hc,upper d hd,show (0:ℤ)<3^(3*r) by positivity]

#print axioms gap
#print axioms missing
#print axioms absent
end ThreeCubesResearch.XS.Tri.Six

import Dec27CRSplitSelect

/-! Choosing a conjugate over a marked split prime. -/

namespace ThreeCubesResearch.CRSplit

def side {R : Type*} [CommRing R] (m K B z t j : R) : R :=
  2*B+3*m^2*K^2*(z-K)+j*(m*t*(z-K))

theorem branch_field {F : Type*} [Field F] {m K B C D a j : F}
    (h2 : (2:F)≠0) (h3 : (3:F)≠0)
    (hb : B=m^2*K^3-3) (hc : C=m^2*K^4+24*K) (hd : D=4*B)
    (ha : m^2*a^3-3=0) (hj : j^2+3=0)
    (nb : m^2*K^3-3≠0) (nw : K^2-2*K*a-2*a^2≠0) :
    D≠0 ∧ ∃ u : F, u≠0 ∧ 3*u^2=D*a-C ∧
      side m K B a u j=0 ∧ side m K B a u (-j)≠0 := by
  let W := K^2-2*K*a-2*a^2
  have hm : m≠0 := by intro e;simp [e,h3] at ha
  have hn : a-K≠0 := by
    intro e
    rw [sub_eq_zero.mp e] at ha
    exact nb ha
  have hd' : D≠0 := by
    rw [hd,hb,show (4:F)=2^2 by ring]
    exact mul_ne_zero (pow_ne_zero _ h2) nb
  let u := j*m*W/3
  have he : 3*u=j*m*W := by unfold u;field_simp
  have hu : j*u= -(m*W) := by
    apply mul_left_cancel₀ h3
    linear_combination j*he+m*W*hj
  have hnu : u≠0 := by
    intro e
    rw [e,mul_zero] at hu
    exact mul_ne_zero hm nw (by linear_combination hu)
  have es : 3*u^2= -(m^2*W^2) := by linear_combination u*he+m*W*hu
  have ea : 2*B+3*m^2*K^2*(a-K)=m^2*(a-K)*W := by
    unfold W
    linear_combination 2*hb+2*ha
  refine ⟨hd',u,hnu,?_,?_,?_⟩
  · rw [es]
    unfold W
    linear_combination -a*hd+hc-4*a*hb-4*(2*K+a)*ha
  · unfold side
    linear_combination ea+m*(a-K)*hu
  · have eq : side m K B a u (-j)=2*m^2*(a-K)*W := by
      unfold side
      linear_combination ea-m*(a-K)*hu
    rw [eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ hm)) hn) nw

variable {m K B C D t z a j : ℤ} {p : ℕ}

theorem Chart.branch (c : Chart m 1 K B C D t z) (hp : p.Prime) (hs : p%3=1)
    (ha : (p:ℤ)∣m^2*a^3-3) (hj : (p:ℤ)∣j^2+3) (good : Good m K p a) :
    IsCoprime (p:ℤ) D ∧ ∃ u : ℤ, (u:ZMod p)≠0 ∧ (p:ℤ)∣3*u^2-(D*a-C) ∧
      (p:ℤ)∣side m K B a u j ∧ ¬(p:ℤ)∣side m K B a u (-j) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2,h3⟩ := prime_two_three hp (split_gt hp hs)
  have hb := congrArg (fun x : ℤ => (x:ZMod p)) c.s.e
  have hc := congrArg (fun x : ℤ => (x:ZMod p)) c.ce
  have hd := congrArg (fun x : ℤ => (x:ZMod p)) c.de
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hj
  push_cast at ha hj hb hc hd
  simp only [mul_one] at hb hc hd
  obtain ⟨hD,u,hu,eu,sa,sb⟩ := branch_field h2 h3 hb hc hd ha hj good.1 good.2
  refine ⟨cp_cast hp hD,u.val,by simpa using hu,?_,?_,?_⟩
  · rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using sub_eq_zero.mpr eu
  · rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [side] using sa
  · rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [side] using sb

#print axioms Chart.branch

end ThreeCubesResearch.CRSplit

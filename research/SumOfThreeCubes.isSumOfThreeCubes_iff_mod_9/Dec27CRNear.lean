import Dec27CRFire

/-! Arbitrarily large levels of both signs congruent to the prescribed
target, with a two-thirds power bound and fixed coordinate congruences. -/
namespace ThreeCubesResearch.CubicReturn.Line

variable {n M a u r H t w s d : ℤ}

theorem Shot.sector (o : Seed n M a u r) (p : Shot n M a u r H t w s d) :
    4*a^2*s≤d ∧ d≤2*a^3*s := by
  have hu := o.hu
  have ha := o.ha
  have bp := o.bpos
  have hc : 0<B a*u^2 := by positivity
  have lo := p.bottom
  have hi := p.order
  have hw : 0<w := by omega
  have hs : 0<s := by omega
  have hd := p.dpos
  have q₁ := p.form
  unfold q A at q₁
  have a₂ : 100≤a^2 := by nlinarith
  have a₄ : 1≤a^4 := by nlinarith [sq_nonneg (a^2-5)]
  have a₆ : 100*a^4≤a^6 :=
    by nlinarith only [mul_le_mul_of_nonneg_right a₂ (show 0≤a^4 by positivity)]
  have a₈ : a^2≤a^6 := by nlinarith
  constructor
  · have h : 3*(4*a^2*s)^2 ≤ 3*d^2 := by
      have h₁ : 60*a^4+2≤4*a^6 := by omega
      have h₂ : B a*u^2 ≤ s^2 := by nlinarith
      have h₃ : s*w ≤ s^2 := by nlinarith
      nlinarith only [q₁,mul_le_mul_of_nonneg_right h₁ (sq_nonneg s),
        mul_le_mul_of_nonneg_left h₃ (show 0≤a^4 by positivity),h₂,
        show 0≤a^2*w^2 by positivity]
    nlinarith
  have h : 3*d^2≤3*(2*a^3*s)^2 := by
    have h₁ : 4*a^6-1+12*a^2≤12*a^6 := by nlinarith
    have h₂ : w^2 ≤ s^2 := by nlinarith
    nlinarith only [q₁,hc,mul_le_mul_of_nonneg_right h₁ (sq_nonneg s),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg a),show 0≤a^4*s*w by positivity]
  have h₁ : 0<2*a^3*s := by positivity
  nlinarith only [hd,h₁,h]

structure Near (n M a u r H m : ℤ) : Prop where
  target : m ≡ n [ZMOD M]
  rep : ∃ x y z s w : ℤ, m=x^3+y^3+z^3 ∧ s=x+y ∧ z=w-a^2*s ∧
    2*x ≡ u+(2*a*r-a^3*u) [ZMOD 20*M] ∧ 2*y ≡ u-(2*a*r-a^3*u) [ZMOD 20*M] ∧
    z ≡ r-a^2*u [ZMOD 20*M] ∧
    H≤w ∧ w ≤ s ∧ 4*a^2*s≤x-y ∧ x-y≤2*a^3*s ∧
    4*m=4*w^3-B a*u^2*s ∧ |m|^3≤gain (20*M) (B a*u^2)*s^2

theorem Shot.result (o : Seed n M a u r) (p : Shot n M a u r H t w s d) :
    ∃ m, Near n M a u r H m ∧ ((t= -4*H ∧ m< -H) ∨ (t=4*H ∧ H ≤ m)) := by
  obtain ⟨y,hy⟩ := p.parity
  let x := s-y
  let z := w-a^2*s
  let m := x^3+y^3+z^3
  have h₁ : 2*x=s+d := by unfold x; omega
  have h₂ : 2*y=s-d := by omega
  have hm : 4*m=4*w^3-B a*u^2*s := by
    unfold m z
    rw [Line.level x y h₁ h₂,p.form]
    ring
  obtain ⟨wr,su,dd⟩ := p.coord
  obtain ⟨l,b⟩ := p.sector o
  have bym : m ≡ n [ZMOD M] := by
    obtain ⟨j,hj⟩ := p.level
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-5*j,?_⟩
    apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
    linear_combination -hm-hj
  have bd : |m|^3≤gain (20*M) (B a*u^2)*s^2 := by
    have h : |m|≤|4*m| := by rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<4)];have := abs_nonneg m;omega
    rw [hm] at h
    exact (show |m|^3≤|4*w^3-B a*u^2*s|^3 by gcongr).trans p.bound
  refine ⟨m,⟨bym,x,y,z,s,w,rfl,by unfold x;ring,rfl,?_,?_,wr.sub (su.mul_left _),
    p.large,p.order,by omega,by omega,hm,bd⟩,?_⟩
  · rw [h₁]
    exact su.add dd
  · rw [h₂]
    exact su.sub dd
  have := p.side
  omega

theorem all_moduli (hm : 0<M) (hn : valid n) :
    ∃ a u r : ℤ, Seed n M a u r ∧ ∀ H : ℤ, 0<H →
      ∃ m l : ℤ, m< -H ∧ H≤l ∧ Near n M a u r H m ∧ Near n M a u r H l := by
  obtain ⟨a,u,r,o⟩ := seed hm hn
  refine ⟨a,u,r,o,?_⟩
  intro H hh
  obtain ⟨_,_,_,p⟩ := o.fire hh (Or.inl rfl)
  obtain ⟨_,_,_,q⟩ := o.fire hh (Or.inr rfl)
  obtain ⟨m,h₁,l₁⟩ := p.result o
  obtain ⟨l,h₂,l₂⟩ := q.result o
  exact ⟨m,l,by omega,by omega,h₁,h₂⟩

#print axioms all_moduli
end ThreeCubesResearch.CubicReturn.Line

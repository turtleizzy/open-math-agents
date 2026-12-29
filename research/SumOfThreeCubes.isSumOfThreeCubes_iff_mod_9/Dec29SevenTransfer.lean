import Dec29SevenMinimum

/-! Short independent directions in the kernel by a finite counting argument. -/
namespace ThreeCubesResearch.Seven

open Stride FX.Mesh Finset

variable {q : ℕ} {J : Vec} {Q C a L R : ℤ}

theorem rule_out (l : 0< L) (p : 0< Q) (r : 0< R) (s : L^3≤ Q^2)
    (w : 128*Q ≤ R*L) (g : R^3≤ Q*C) (h : L^2≤1024*a*Q) :
    1< C ∧ 4*R< C*a ∧ 32*R^2< C*L ∧ 384*R^3< C*(385*R^3) := by
  have e : 1< C := by
    apply lt_of_mul_lt_mul_left _ p.le
    have e1 : Q< R^3 := by
      apply lt_of_mul_lt_mul_right _ (by positivity : 0≤ Q^2)
      linarith [pow_le_pow_left₀ (by positivity) w 3,mul_le_mul_of_nonneg_left s
        (show 0≤ R^3 by positivity),show 0< Q^3 by positivity]
    simpa using e1.trans_le g
  refine ⟨e,?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ (by positivity : 0≤1024*Q^2)
    have ge := mul_le_mul g h (sq_nonneg L) (by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w 2) r.le,
      show 0< R*Q^2 by positivity]
  · apply lt_of_mul_lt_mul_right _ p.le
    linarith [mul_le_mul_of_nonneg_right g l.le,mul_le_mul_of_nonneg_left w (sq_nonneg R),
      show 0< R^2*Q by positivity]
  · linarith [mul_lt_mul_of_pos_right e (by positivity : 0< R^3),show 0< R^3 by positivity]

theorem transfer (p : 0< q) (l : 0< L) (s : L^3≤(q:ℤ)^2) (r : 0< R)
    (w : 128*(q:ℤ)≤ R*L) (two : areas q J L) :
    frame (ker q J) (2*R) := by
  obtain ⟨u,hu,nu,low⟩ := minimum p J
  have h := kernel_min p l s two u hu nu
  obtain ⟨A,b,t,c⟩ := dense p J R r.le
  have g : R^3 ≤ (q:ℤ)*A.card := (pow_le_pow_left₀ r.le (by omega : R≤ R+1) 3).trans b
  obtain ⟨e,d,f,j⟩ := rule_out l (by positivity) r s w g h
  by_contra no
  let P := fun v => ker q J v ∧ sz v≤2*R
  have dif : ∀ x∈A, ∀ y∈A, P (x-y) := fun x hx y hy =>
    ⟨c x hx y hy,(sub_sz _ _).trans (by linarith [t x hx,t y hy])⟩
  have triple (x y z) (a : P x) (b : P y) (c : P z) (k : det x y z≠0) :
      385*R^3≤ |det x y z| := (no ⟨x,y,z,a.1,b.1,c.1,a.2,b.2,c.2,k⟩).elim
  rcases rank_bound t dif (fun x h => low x h.1) (fun x y i j => two x y i.1 j.1)
    (by positivity) triple with i|i|i|i
  · omega
  · exact d.not_ge i
  · exact f.not_ge i
  · exact j.not_ge i

#print axioms rule_out
#print axioms transfer

end ThreeCubesResearch.Seven

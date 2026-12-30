import Dec30SecLift

/-! Reduction of the refined inverse equations over an arbitrary residue field. -/
namespace ThreeCubesResearch.SecantMap

set_option maxHeartbeats 950000
variable {R : Type*} [Field R]

private theorem coprime (u : ℚ) (h : (u.den:R)=0) : (u.num:R)≠0 := by
  obtain ⟨a,b,he⟩ := u.isCoprime_num_den
  have hh := congrArg (fun k : ℤ => (k:R)) he
  push_cast at hh
  intro e
  simp [h,e] at hh

theorem local_eq {n s l u : ℤ} {z : ℚ} (hn : n≠0) (hs : s≠0)
    (ht : top (s:R) u≠0) (hi : ImageAt n s l u z) :
    ∃ a b : R, a^3=(n:R)*b ∧ refined (n:R) s l u a b=0 := by
  have hd : (z.den:R)≠0 := by
    obtain ⟨q,hq⟩ := (image_squares hs hi).2
    have h := congrArg (fun k : ℤ => (k:R)) hq
    push_cast at h
    intro e
    apply ht
    unfold top
    rw [h,e]
    ring
  let w : ℚ := z^3/n
  have hn' : (n:ℚ)≠0 := by exact_mod_cast hn
  have hw : z^3=n*w := by unfold w;field_simp
  have hr : refined (n:ℚ) s l u z w=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 3 hn')
    unfold w
    rw [refines _ _ _ _ _ hn']
    exact fiber_zero (by exact_mod_cast hs) hi
  obtain ⟨e0,e1⟩ := clear_pair (n:=n) (s:=s) (l:=l) (u:=u) hw hr
  have h0 := congrArg (fun k : ℤ => (k:R)) e0
  have h1 := congrArg (fun k : ℤ => (k:R)) e1
  unfold top clearTail at h1
  push_cast at h0 h1
  have hw' : (w.den:R)≠0 := by
    intro e
    have hc := coprime w e
    rw [e,zero_mul,zero_add] at h1
    exact mul_ne_zero (mul_ne_zero ht (pow_ne_zero 2 hd)) (pow_ne_zero 3 hc) h1
  refine ⟨(z.num:R)/z.den,(w.num:R)/w.den,?_,?_⟩
  · field_simp
    linear_combination h0
  apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 3 hw'))
  rw [expand _ _ _ _ _ _ _ _ hd hw']
  exact h1

#print axioms local_eq

end ThreeCubesResearch.SecantMap

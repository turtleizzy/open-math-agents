import Dec29RootBarrierChoose

/-! Every nonintegral center with nonzero elimination coefficient forces a lower growth exponent of at least (1 + √3) / 2. -/
namespace ThreeCubesResearch.RootBarrier

open Stride FX.Mesh Seven Block

theorem Bad.obstruction {n D : ℤ} {A : Vec} {T : ℕ → Vec} {E p a b : ℕ}
    (w : Bad D A E p) (f : Fixed n D A E T) (d : 2*a*(a+b)< b^2)
    (C : ℤ) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ C*(q:ℤ)^(a+b)< sz (T q)^b := by
  obtain ⟨h,k,r⟩ := rates d
  let m := (coeff A 0).natAbs
  let M := p^m
  have sp := w.prime.pos
  have pm : 0< M := by unfold M; positivity
  have sm : |coeff A 0| < (M:ℤ) := by
    have g : m < M := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left w.prime.two_le _)
    have e : (m:ℤ)< (M:ℤ) := by exact_mod_cast g
    simpa only [m, Int.natCast_natAbs] using e
  obtain ⟨W,height⟩ := window_size (budget A D E) M p (2*(h+k))
  obtain ⟨t,nt,big,v⟩ := pick ((M:ℤ)^a*(18*cost A E)^b*C)
    ((2*(E:ℤ)+1)*|coeff A 0|) E W N (a+b) p w.prime.one_lt
  let x := p^t
  let B := M*x^(2*(h+k))
  have px : 0< x := by unfold x; positivity
  have s := w.scales r (m:=m) (t:=t) rfl rfl sm big
  obtain ⟨g,S,j,rg,pj,bj,u⟩ := gain s f (height t)
  have pg := (limits s rg).1
  have xb : x≤ B :=
    (Nat.le_self_pow (by have := r.hp;omega) x).trans (Nat.le_mul_of_pos_left _ pm)
  refine ⟨g*B*j,nt.trans_le (xb.trans ((Nat.le_mul_of_pos_left _ pg).trans
    (Nat.le_mul_of_pos_right _ pj))),?_⟩
  by_contra! z
  exact (v j bj).not_ge (paid r px pm rfl f.pos rg u z)

#print axioms Bad.obstruction

end ThreeCubesResearch.RootBarrier

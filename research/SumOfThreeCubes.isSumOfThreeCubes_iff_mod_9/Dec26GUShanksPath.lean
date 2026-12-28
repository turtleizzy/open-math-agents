import Dec26GUShanksBack
import Dec26GURecReduce

/-! Choose a terminal row with either 1 or 4 in its second position. -/
namespace ThreeCubesResearch.GUShanks
open GURec
variable {p q : State ℤ}

theorem pull (na : p.a≠0) (nb : p.b≠0) (k : ℕ) (h : Tall q)
    (ea : (p.go k).a=q.a) (eb : (p.go k).b=q.b) :
    ∃ r : State ℤ, Tall r ∧ r.a=p.a ∧ r.b=p.b ∧ r.go k=q ∧ q.x+k≤r.x := by
  induction k generalizing p with
  | zero => exact ⟨q,h,ea.symm,eb.symm,rfl,by simp⟩
  | succ k ih =>
    rw [State.go_shift] at ea eb
    obtain ⟨⟨a,b,y,z,m⟩,s,e,f,u,v⟩ := ih (p:=p.next) (mul_ne_zero na nb)
      (mul_ne_zero (mul_ne_zero na nb) nb) ea eb
    change a=p.a*p.b at e
    change b=p.a*p.b*p.b at f
    subst a b
    obtain ⟨x,l,t,lt,ex⟩ := step na nb s
    have hy : 0<y := lt_of_lt_of_le s.pos s.ordered
    have yy : y≤y^2 := by nlinarith [mul_nonneg hy.le (show 0≤y-1 by omega)]
    change q.x+(k:ℤ)≤y at v
    refine ⟨⟨p.a,p.b,x,y,l⟩,t,rfl,rfl,?_,?_⟩
    · rw [State.go_shift,ex,u]
    change q.x+((k+1:ℕ):ℤ)≤x
    omega

def Use (a b w : ℤ) : Prop :=
  w=1 ∨ w=4 ∧ (a:ZMod 8)^2=1 ∧ (b:ZMod 8)=3

theorem Use.triple {w : ℤ} (u : Use p.a p.b w) (h : 0<p.a*p.b) :
    Use (p.go 3).a (p.go 3).b w ∧ 0<(p.go 3).a*(p.go 3).b := by
  have a3 : (p.go 3).a=p.a*(p.a^2*p.b^4)^2 := by
    change p.next.next.next.a=_
    dsimp [State.next]
    ring
  have b3 : (p.go 3).b=p.b*(p.a^4*p.b^6)^2 := by
    change p.next.next.next.b=_
    dsimp [State.next]
    ring
  have na := left_ne_zero_of_mul h.ne'
  have nb := right_ne_zero_of_mul h.ne'
  rw [a3,b3]
  refine ⟨?_,?_⟩
  · rcases u with e|⟨e,ha,hb⟩
    · exact Or.inl e
    refine Or.inr ⟨e,?_,?_⟩
    · push_cast
      rw [ha,hb,mul_pow,ha]
      decide
    push_cast
    rw [show (p.a:ZMod 8)^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,ha];decide,hb]
    decide
  rw [mul_mul_mul_comm]
  exact mul_pos h (mul_pos (sq_pos_of_ne_zero (by positivity)) (sq_pos_of_ne_zero (by positivity)))

theorem Use.many {w : ℤ} (u : Use p.a p.b w) (h : 0<p.a*p.b) (k : ℕ) :
    Use (p.go (3*k)).a (p.go (3*k)).b w ∧ 0<(p.go (3*k)).a*(p.go (3*k)).b := by
  induction k with
  | zero => exact ⟨u,h⟩
  | succ k ih =>
    rw [Nat.mul_succ,State.go_add]
    exact ih.1.triple ih.2

variable {a b w : ℤ}

theorem tail (u : Use a b w) (h : 0<a*b) :
    ∃ l : ℤ, Tall ⟨a,b,w^3+a*b,w,l⟩ ∧ (w=4 → l%2=1) := by
  let x := w^3+a*b
  have hw : 0<w := by rcases u with e|⟨e,_⟩ <;> omega
  have e : ∃ l : ℤ, w*l=1+b*x^2 ∧ (w=4 → l%2=1) := by
    rcases u with e|⟨e,ha,hb⟩
    · exact ⟨1+b*x^2,by rw [e,one_mul],by omega⟩
    subst w
    have hd : (8:ℤ)∣1+b*x^2-4 := by
      change (↑(8:ℕ):ℤ) ∣ 1+b*x^2-4
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      unfold x
      push_cast
      rw [hb,show (64:ZMod 8)=0 by decide,zero_add,mul_pow,ha]
      decide
    exact ⟨(1+b*x^2)/4,by omega,by omega⟩
  obtain ⟨l,hl,par⟩ := e
  have wc : IsCoprime w (a*b) := by
    refine ⟨l-b*w^2*(x+a*b),-b*(a*b),?_⟩
    unfold x at hl ⊢
    linear_combination hl
  have xc : IsCoprime x (a*b) := by
    obtain ⟨i,j,e⟩ := (show IsCoprime (w^3) (a*b) from wc.pow_left)
    exact ⟨i,j-i,by unfold x; linear_combination e⟩
  have ab : |a|≤a*b := by
    have e : |a|≤|a*b| := by
      rw [abs_mul]
      have hb := abs_pos.mpr (right_ne_zero_of_mul h.ne')
      exact le_mul_of_one_le_right (abs_nonneg _) (by omega)
    rwa [abs_of_pos h] at e
  have pw : 0<w^3 := by positivity
  refine ⟨l,⟨?_,⟨-b*x,l,?_⟩,xc,wc,hw,?_,.inr ?_⟩,par⟩
  · change l*x*w=b*x^3+w^3+a*b
    unfold x at hl ⊢
    linear_combination (w^3+a*b)*hl
  · change -b*x*x+l*w=1
    linear_combination hl
  · change w≤w^3+a*b
    rcases u with he|⟨he,_⟩ <;> rw [he] <;> nlinarith
  change |a|<w^3+a*b
  omega

#print axioms pull
#print axioms Use.many
#print axioms tail
end ThreeCubesResearch.GUShanks

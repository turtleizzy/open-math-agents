import Dec29StrideLimit

/-! The limit of each column belongs to the common affine space of the tail. -/
namespace ThreeCubesResearch.Stride

structure Carrier (U : Vec) (v : ℕ → Vec) (n : ℤ) (L : ℕ)
    {K : Type} [Field K] [CharZero K] (X Y Z : K) : Prop where
  value : X^3+Y^3+Z^3=n
  tangent : ∀ i ≥ L, v i 0*X^2+v i 1*Y^2+v i 2*Z^2=0
  plane : U 0*X^2+U 1*Y^2+U 2*Z^2=n
  form : ∀ a b c : ℤ, (∀ i ≥ L, a*v i 0+b*v i 1+c*v i 2=0) →
    a*X+b*Y+c*Z = ((a*U 0+b*U 1+c*U 2:ℤ):K)

variable {s : Path} {n : ℤ} {p e J L : ℕ} [Fact p.Prime] (u : Rate s n p e J)

theorem Rate.affine (a b c : ℤ_[p])
    (h : ∀ i ≥ L, a*s.step i 0+b*s.step i 1+c*s.step i 2=0) :
    a*u.limit 0+b*u.limit 1+c*u.limit 2=a*s.T L 0+b*s.T L 1+c*s.T L 2 := by
  have eq (k : ℕ) (hk : L≤ k) : a*s.T k 0+b*s.T k 1+c*s.T k 2 =
      a*s.T L 0+b*s.T L 1+c*s.T L 2 := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [s.next]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul]
      linear_combination ih + (s.q k:ℤ_[p]) * h k hk
  apply PadicInt.ext_of_toZModPow.mp
  intro r
  let j := J+r*e+L
  have h' := congrArg (PadicInt.toZModPow r (p:=p)) (eq j (by unfold j;omega))
  simp only [map_add,map_mul,map_intCast,u.read _ (show J+r*e≤ j by unfold j;omega)] at h' ⊢
  exact h'

noncomputable def Rate.pt (u : Rate s n p e J) (a : Fin 3) : ℚ_[p] := u.limit a

theorem Rate.support (ps : Persistent s n L) :
    Carrier (s.T L) s.step n L (u.pt 0) (u.pt 1) (u.pt 2) := by
  have eq : (u.pt 0)^3+(u.pt 1)^3+(u.pt 2)^3=n := by
    have g := congrArg (fun x : ℤ_[p] => (x:ℚ_[p])) u.value
    push_cast at g
    exact g
  refine ⟨eq,?_,?_,?_⟩
  · intro i hi
    have g := congrArg (fun x : ℤ_[p] => (x:ℚ_[p])) (u.tangent ps i hi)
    push_cast at g
    exact g
  · have g := u.affine (u.limit 0^2) (u.limit 1^2) (u.limit 2^2) (L:=L)
      (fun i hi => by linear_combination u.tangent ps i hi)
    have f := congrArg (fun x : ℤ_[p] => (x:ℚ_[p])) g
    push_cast at f
    dsimp [Rate.pt] at eq ⊢
    linear_combination eq-f
  · intro a b c h
    have g := u.affine a b c (L:=L) (fun i hi => by exact_mod_cast h i hi)
    have f := congrArg (fun x : ℤ_[p] => (x:ℚ_[p])) g
    push_cast at f ⊢
    exact f

#print axioms Rate.affine
#print axioms Rate.support

end ThreeCubesResearch.Stride

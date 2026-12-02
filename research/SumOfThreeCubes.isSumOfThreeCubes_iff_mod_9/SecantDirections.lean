import SecantRepulsion

/-! The rational secants which meet the Fermat curve at infinity can
be classified without requiring individual numerators to be primitive. -/
namespace ThreeCubesResearch.SecantDirections

open CubeDescentFamily SecantRepulsion

private theorem swap_pair {n x y z u v : ℚ} (hn : ∀ q : ℚ, q^3≠n)
    (hp : x^3+y^3+z^3=n) (hq : u^3+v^3+z^3=n)
    (hdir : (x-u)^3+(y-v)^3=0) : (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have eqn : x-u= -(y-v) := (show Odd 3 by decide).pow_injective (by linear_combination hdir)
  have hnz : x+y≠0 := by
    intro h
    apply hn z
    have hx : x= -y := by linarith
    rw [hx] at hp; linear_combination hp
  have cross : (x+y)*((x-u)*(x-v))=0 := by
    have hv : v=x+y-u := by linarith
    rw [hv] at hq ⊢; linear_combination (hp-hq)/3
  rcases mul_eq_zero.mp ((mul_eq_zero.mp cross).resolve_left hnz) with h | h
  · exact .inl ⟨by linarith,by linarith⟩
  · exact .inr ⟨by linarith,by linarith⟩

private def totalQ (P : Fin 3 → ℚ) := P 0^3+P 1^3+P 2^3

theorem matching_coordinates {n : ℚ} (hn : ∀ q : ℚ, q^3≠n) (P Q : Fin 3 → ℚ)
    (hp : totalQ P=n) (hq : totalQ Q=n) (hdir : totalQ (fun i => P i-Q i)=0) :
    ∀ i, ∃ j, P i=Q j := by
  unfold totalQ at hp hq hdir
  dsimp only at hdir
  have zero : P 0=Q 0 ∨ P 1=Q 1 ∨ P 2=Q 2 := by
    by_contra! ne
    exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
      (P 0-Q 0) (P 1-Q 1) (-(P 2-Q 2)) (sub_ne_zero.mpr ne.1) (sub_ne_zero.mpr ne.2.1)
      (neg_ne_zero.mpr (sub_ne_zero.mpr ne.2.2)) (by linear_combination hdir)
  rcases zero with z | z | z
  · obtain h | h := swap_pair (x:=P 1) (y:=P 2) (z:=P 0) (u:=Q 1) (v:=Q 2) hn
      (by linear_combination hp) (by rw [z]; linear_combination hq) (by rw [z] at hdir; linear_combination hdir)
    · intro i; exact ⟨i,by fin_cases i <;> first | exact z | exact h.1 | exact h.2⟩
    · intro i; fin_cases i
      · exact ⟨0,z⟩
      · exact ⟨2,h.1⟩
      · exact ⟨1,h.2⟩
  · obtain h | h := swap_pair (x:=P 0) (y:=P 2) (z:=P 1) (u:=Q 0) (v:=Q 2) hn
      (by linear_combination hp) (by rw [z]; linear_combination hq) (by rw [z] at hdir; linear_combination hdir)
    · intro i; exact ⟨i,by fin_cases i <;> first | exact z | exact h.1 | exact h.2⟩
    · intro i; fin_cases i
      · exact ⟨2,h.1⟩
      · exact ⟨1,z⟩
      · exact ⟨0,h.2⟩
  · obtain h | h := swap_pair (x:=P 0) (y:=P 1) (z:=P 2) (u:=Q 0) (v:=Q 1) hn
      hp (by rw [z]; exact hq) (by rw [z] at hdir; linear_combination hdir)
    · intro i; exact ⟨i,by fin_cases i <;> first | exact z | exact h.1 | exact h.2⟩
    · intro i; fin_cases i
      · exact ⟨1,h.1⟩
      · exact ⟨0,h.2⟩
      · exact ⟨2,z⟩

theorem nonzero {n d e : ℤ} {P Q : Vector} (hn : ∀ t : ℚ, t^3≠(n:ℚ))
    (hd : d≠0) (he : e≠0) (hP : total P=n*d^3) (hQ : total Q=n*e^3)
    (i : Fin 3) (hi : ¬d∣e*P i) : total (difference P Q d e)≠0 := by
  intro hzero
  let p (j : Fin 3) := (P j:ℚ)/d
  let q (j : Fin 3) := (Q j:ℚ)/e
  have dd : (d:ℚ)≠0 := by exact_mod_cast hd
  have ee : (e:ℚ)≠0 := by exact_mod_cast he
  have norm {S : Vector} {v : ℤ} (hv : (v:ℚ)≠0) (hS : total S=n*v^3) :
      totalQ (fun j => (S j:ℚ)/v)=n := by
    have eq := congrArg (Int.castRingHom ℚ) hS
    simp only [total,map_add,map_pow,map_mul,Int.coe_castRingHom] at eq
    unfold totalQ; field_simp; linear_combination eq
  have dir : totalQ (fun j => p j-q j)=0 := by
    have eq := congrArg (Int.castRingHom ℚ) hzero
    simp only [total,difference,map_add,map_sub,map_pow,map_mul,map_zero,Int.coe_castRingHom] at eq
    dsimp [totalQ,p,q]; field_simp; linear_combination eq
  obtain ⟨j,ej⟩ := matching_coordinates hn p q (norm dd hP) (norm ee hQ) dir i
  apply hi
  refine ⟨Q j,?_⟩
  dsimp [p,q] at ej; field_simp at ej
  exact_mod_cast (show (e:ℚ)*P i=(d:ℚ)*Q j by linear_combination ej)

end ThreeCubesResearch.SecantDirections

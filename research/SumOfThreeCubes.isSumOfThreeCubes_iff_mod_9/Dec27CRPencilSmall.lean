import Dec27CRPencilLift

/-! Explicit slope choices at every exceptional prime. The only requirement
on a slope at p is a single projective residue class modulo p. -/
namespace ThreeCubesResearch.CRPencil

variable {p : ℕ} {u v n z k l c : ℤ}

theorem inverse (h : IsCoprime u v) (e : v ≡ c*u [ZMOD p]) :
    ∃ z : ℤ, u*z ≡ 1 [ZMOD p] ∧ v*z ≡ c [ZMOD p] := by
  obtain ⟨a,b,g⟩ := h
  have t : u*(a+b*c) ≡ 1 [ZMOD p] := by
    rw [show u*(a+b*c)=a*u+b*(c*u) by ring,←g]
    exact (e.symm.mul_left _).add_left _
  exact ⟨_,t,(e.mul_right _).trans (by rw [mul_assoc];simpa using t.mul_left c)⟩

private theorem nz (hp : p.Prime) (e : u*z ≡ 1 [ZMOD p]) : ¬(p:ℤ)∣z := by
  intro d
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one
    (by simpa using dvd_add (dvd_mul_of_dvd_right d u) e.dvd))

theorem level (hp : p.Prime) (h3 : p≠3) (hn : (p:ℤ)∣n)
    (e : u*z ≡ 1 [ZMOD p]) (g : v*z ≡ 1 [ZMOD p]) (j : ℕ) : At u v n p j := by
  have t : v*z+(-1) ≡ 0 [ZMOD p] := by simpa using g.add_right (-1)
  have a : F u v z (-1) ≡ n [ZMOD p] := by
    refine (((e.pow 3).add (t.pow 3)).add (Int.ModEq.refl ((-1)^3))).trans ?_
    norm_num
    exact Int.modEq_zero_iff_dvd.mpr hn |>.symm
  have h : ¬(p:ℤ)∣dl v z (-1) := by
    intro d
    have b : dl v z (-1) ≡ 3 [ZMOD p] := by
      simpa [dl] using ((t.pow 2).add_right 1).mul_left 3
    have w : (p:ℤ)∣3 := by simpa using dvd_add d b.dvd
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast w))
  obtain ⟨l',q,_⟩ := lift hp (F u v z) 2 (3*(v*z+2*(-1))) (k:=-1)
    (d:=dl v z (-1)) (L:=0) (fun y => by unfold F dl;ring)
    (by simpa using h) (by simpa using a) j
  exact ⟨_,_,q,fun d => (nz hp e d).elim⟩

theorem unit_small (sm : p=2 ∨ p=7) (hn : ¬(p:ℤ)∣n)
    (e : u*z ≡ 1 [ZMOD p]) (g : v*z ≡ 0 [ZMOD p]) (j : ℕ) : At u v n p j := by
  have hp : p.Prime := by rcases sm with rfl|rfl <;> decide
  have h3 : ¬(p:ℤ)∣3 := by rcases sm with rfl|rfl <;> decide
  have t : ∃ x y : ZMod p, x^3+y^3+y^3=n := by
    apply (show ∀ a : ZMod p, ∃ x y : ZMod p, x^3+y^3+y^3=a from ?_)
    rcases sm with rfl|rfl <;> decide
  obtain ⟨x,y,t⟩ := t
  have a : (u:ZMod p)*z=1 := by simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr e
  have b : (v:ZMod p)*z=0 := by simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr g
  apply scale hp h3 hn _ j
  exact ⟨z*x,y,by simpa [←mul_assoc,a,b] using t⟩

private theorem cube {a b : ℤ} (e : a ≡ b [ZMOD 3]) : a^3 ≡ b^3 [ZMOD 9] := by
  obtain ⟨x,g⟩ := e.dvd
  exact Int.modEq_iff_dvd.mpr ⟨x*(a^2+3*a*x+3*x^2),by rw [show b=a+3*x by omega];ring⟩

theorem at_three (e : F u v k l ≡ n [ZMOD 9])
    (h : ¬3∣(v*k+l)^2+l^2) (j : ℕ) : At u v n 3 j := by
  obtain ⟨r,er⟩ := e.dvd
  obtain ⟨x,hx⟩ := CRMixed.series (a:=6) (d:=3*(v*k+2*l)) Nat.prime_three
    (by decide) (dvd_mul_right _ _) h r j
  refine ⟨k,l+3*x,?_,?_⟩
  · rw [show F u v k (l+3*x)=F u v k l+
          9*(6*x^3+3*(v*k+2*l)*x^2+((v*k+l)^2+l^2)*x) by unfold F;ring,
        show n=F u v k l+9*r by omega]
    exact (hx.mul_left 9).add_left _
  intro d b
  have a : 3∣l := by norm_num at b;omega
  apply h
  exact dvd_add (dvd_pow (dvd_add (dvd_mul_of_dvd_right (by simpa using d : 3∣k) v) a)
    (by decide)) (dvd_pow a (by decide))

theorem three (e : u*z ≡ 1 [ZMOD 3]) (g : v*z ≡ (if 9∣n then 2 else 0) [ZMOD 3])
    (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (j : ℕ) : At u v n 3 j := by
  by_cases d : 9∣n
  · rw [if_pos d] at g
    apply at_three (k:=z) (l:=0) _ _ j
    · unfold F
      rw [add_zero]
      refine (((cube e).add (cube g)).add (Int.ModEq.refl (0^3))).trans ?_
      unfold Int.ModEq
      norm_num
      omega
    · have a := (g.pow 2).dvd
      norm_num at a ⊢
      omega
  rw [if_neg d] at g
  obtain ⟨s,m,us,q⟩ := BinaryRoot.pair_three ok
  have seed := (q.resolve_left (fun t => d t.1)).2
  have a : u*(z*m) ≡ m [ZMOD 3] := by simpa [mul_assoc] using e.mul_right m
  have b : v*(z*m)+(-s) ≡ -s [ZMOD 3] := by
    simpa [mul_assoc] using (g.mul_right m).add_right (-s)
  apply at_three (k:=z*m) (l:=-s) _ _ j
  · refine (((cube a).add (cube b)).add (Int.ModEq.refl ((-s)^3))).trans ?_
    rw [show m^3+(-s)^3+(-s)^3=m^3-2*s^3 by ring]
    exact seed.symm
  intro dv
  have a := (b.pow 2).dvd
  have hs : 3∣2*(-s)^2 := by omega
  exact us (by have h := Int.prime_three.dvd_of_dvd_pow
                  ((Int.prime_three.dvd_or_dvd hs).resolve_left (by decide));omega)

#print axioms level
#print axioms unit_small
#print axioms three
end ThreeCubesResearch.CRPencil

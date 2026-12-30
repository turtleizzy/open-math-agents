import Dec30SupportUnique

/-! Normalize the progression step to the unique active prime. -/
namespace ThreeCubesResearch.Support

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder Axes
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {a q m : ℕ}

theorem prime_to (f : Fixed n D A E T) (s : Slow a b T) (rate : 5*a<2*b)
    (nd : D≠0) (hn : ∀ y : ℤ, y^3≠n)
    (hp : p.Prime) (u : Active D A T p) (away : ¬p∣q)
    (mq : q∣m) (mp : 0< m) (i : Fin 3) : (q:ℤ)∣D*T m i-A i := by
  rw [dvd_sub_comm,Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro r k hr d
  by_cases z : k=0
  · simp [z]
  have ne : p≠r := fun e => away (e.symm ▸ (dvd_pow_self r z).trans d)
  have h : Agrees D A T r i :=
    by_contradiction fun v => ne (unique_active f s rate nd hn hp hr u ⟨i,v⟩)
  exact Int.natCast_dvd.mp (agrees_above f hr mp (d.trans mq) h)

theorem step_prime (f : Fixed n D A E T) (s : Slow a b T) (rate : 5*a<2*b)
    (nd : D≠0) (hn : ∀ y : ℤ, y^3≠n)
    (hp : p.Prime) (u : Active D A T p) : Fixed n D A p T := by
  refine ⟨f.row,f.level,hp.pos,fun r i => ?_⟩
  have v : ¬p∣1+p*r := hp.coprime_iff_not_dvd.mp (step_coprime r p)
  exact prime_to f s rate nd hn hp u v (dvd_refl _) (by omega) i

theorem one_prime (f : Fixed n D A E T) (s : Slow a b T) (rate : 5*a<2*b)
    (nd : D≠0) (hn : ∀ y : ℤ, y^3≠n) (r : Reduced D A) (h : D.natAbs≠1) :
    ∃ (p j : ℕ), p.Prime ∧ 0< j ∧ D.natAbs=p^j ∧ Active D A T p ∧ Fixed n D A p T ∧
      ∀ q : ℕ, (¬p∣q) → ∀ m : ℕ, q∣m → 0< m → ∀ i, (q:ℤ)∣D*T m i-A i := by
  have k := (denominator f s rate nd hn r).resolve_left h
  obtain ⟨p,j,hp,l,o⟩ := (isPrimePow_nat_iff _).mp k
  have d : (p:ℤ)∣D := Int.natCast_dvd.mpr (by rw [←o];exact dvd_pow_self _ l.ne')
  obtain ⟨i,a⟩ := r _ hp d
  have u : Active D A T p := ⟨i,active_at_denominator d a⟩
  exact ⟨p,j,hp,l,o.symm,u,step_prime f s rate nd hn hp u,fun _ v _ => prime_to f s rate nd hn hp u v⟩

#print axioms prime_to
#print axioms step_prime
#print axioms one_prime

end ThreeCubesResearch.Support

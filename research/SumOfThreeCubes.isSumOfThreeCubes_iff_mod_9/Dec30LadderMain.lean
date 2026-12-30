import Dec30LadderBalanced

/-! Balanced slopes attain the two-fifths cutoff without a distribution assumption. -/
namespace ThreeCubesResearch.Ladder

open Stride RootBarrier Block Switch

variable {n D : ℤ} {A : Vec} {E p a b X Y : ℕ} {T : ℕ → Vec}

theorem at_common (f : Fixed n D A E T) (x : 0< X) (y : 0< Y) (d : X∣Y) :
    ∀ i, (↑(X^(depth b):ℕ):ℤ)∣atPower T E b X i-atPower T E b Y i := by
  exact f.common (B:=X^(depth b)) (u:=multipleAt E (X^(depth b)))
    (w:=multipleAt E (Y^(depth b))) (by positivity)
    (by unfold multipleAt;positivity) (by unfold multipleAt;positivity)
    (dvd_mul_left _ _) ((pow_dvd_pow_of_dvd d _).trans (dvd_mul_left _ _))

/-- A nonintegral prime at a balanced center is incompatible with the
growth bound on the row. -/
theorem no_balanced (f : Fixed n D A E T) (bad : Bad D A E p) (w : Frozen b D A T)
    (pb : 0< b) (wide : Balanced A T p b) : False := by
  obtain ⟨N,u⟩ := late_record f bad w pb wide
  let X (i : ℕ) := p^(N+i)
  have r (i : ℕ) : Room (coeff A 0) p b E (X i) := (u (N+i) (by omega)).1
  have xp (i : ℕ) : 0< X i := by have := (r i).two;omega
  have xp' (i : ℕ) : X i^(depth b)=p^((N+i)*depth b) := (pow_mul ..).symm
  have next (i : ℕ) : X (i+1)=X i*p := by unfold X;rw [←Nat.add_assoc,pow_succ]
  choose F nonzero h using fun i : ℕ => (u (N+i) (by omega)).2
  have adj (i) : Overlap (order b) (F i) (F (i+1)) := by
    have d : X i∣X (i+1) := by rw [next];exact dvd_mul_right _ _
    exact adjacent pb bad.prime bad.nc (r i) (xp' i) d (next i).le
      (at_common f (xp i) (xp _) d) (h i) (h (i+1))
  have step (K : ℤ) (k : 0≤ K) :
      ∃ i, ∀ j, K*sizeOut (F i j)< height (F i j)^2 := by
    have l := Nat.lt_pow_self (n:=N+K.toNat) bad.prime.one_lt
    exact ⟨K.toNat,fun j => (h K.toNat j).save pb (r _) k (by omega)⟩
  obtain ⟨L,U,V,l,law⟩ := common_affine F nonzero adj (fun i j => (h i j).primitive) step
  obtain ⟨J,t⟩ := late_test f bad w pb (fee (coeff A 0) L U V b p)
    (fee_nn _ l _ _ _ _)
  let a := N+J+J
  have e : X a=X J*X J := by unfold X;rw [←pow_add,show N+a=N+J+(N+J) by unfold a;omega]
  have dv : X J∣X a := by rw [e];exact dvd_mul_right _ _
  obtain ⟨i,eq⟩ := law a
  exact refuse bad.prime pb l bad.nc (t (N+J) (by omega)).2 (xp' J) e (r J)
    (h J ⟨0,by omega⟩) (h a i) (at_common f (xp J) (xp a) dv) eq

theorem threshold (f : Fixed n D A E T) (bad : Bad D A E p)
    (s : Slow a b T) (rate : 5*a<2*b) : ¬Balanced A T p b :=
  no_balanced f bad (freeze f s rate) (by omega)

#print axioms no_balanced
#print axioms threshold

end ThreeCubesResearch.Ladder

import Dec29SwitchExtract

/-! The finite scalar approximation theorem used at a single large modulus. -/
namespace ThreeCubesResearch.Switch

def count (E : ℕ) := width E (E*121266)

def Label (E X : ℕ) (w : ℤ) :=
  ∃ (G : ℕ) (z : ℤ), (0< G ∧ G≤ X^121266) ∧
    (∀ g : ℕ, E.Coprime g → g∣G → g≤ X^87490) ∧
    |z|≤(X:ℤ)^417521 ∧ (X:ℤ)^592510∣z-(G:ℤ)*w

variable {S T : ℤ} {E X Y : ℕ}

theorem combine (e : 0< E) (y : 1< Y) (l : X=Y^E) (x : 6≤ X)
    (j : count E≤ X) (h : (count E).factorial≤ X)
    (hit : ∀ i : ℕ, i< count E → Label E X (S+T*i)) :
    Return (X:ℤ) S T := by
  classical
  unfold Label at hit
  choose! G z p k c using hit
  have w (i : ℕ) (u : i< count E) : 0< G i ∧ G i≤ Y^(E*121266) := by
    rw [pow_mul,←l]
    exact p i u
  obtain ⟨r,m,⟨b⟩⟩ := pack (L:=E*121266) e y w k c
  rw [pow_mul Y E,←l] at m
  rw [←l,←pow_succ X 87490,Nat.cast_mul,Nat.cast_pow] at b
  have yp := Nat.le_self_pow e.ne' Y
  rw [←l] at yp
  have jp : 0< count E := Nat.succ_pos _
  exact solve (by exact_mod_cast x) (by omega) (by exact_mod_cast yp) (by positivity)
    (by exact_mod_cast m) jp (by exact_mod_cast j) (by exact_mod_cast h) b

#print axioms combine

end ThreeCubesResearch.Switch

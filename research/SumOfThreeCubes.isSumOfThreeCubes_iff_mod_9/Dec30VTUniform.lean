import Dec30VTOrder

/-! One testing sequence and a simultaneous gcd cutoff over all signed levels. -/
namespace ThreeCubesResearch.VT.Menu

open NX.Toric Monitor CubeDetect WT

set_option maxHeartbeats 1900000

noncomputable section

variable {n a b c d m : ℤ} {G t k : ℕ} {f : ℕ → ℕ}

def shift (f : ℕ → ℕ) (k i : ℕ) := f (k+i)

theorem universal_shift (r : Universal f) (k : ℕ) : Universal (shift f k) := by
  refine ⟨fun _ _ h => r.mono (Nat.add_lt_add_left h k),fun j => r.step (k+j),?_⟩
  intro m v i
  obtain ⟨j,t,y⟩ := r.tests m v (k+i)
  exact ⟨j-k,by omega,by unfold shift;rw [show k+(j-k+1)=j+1 by omega];exact y⟩

def charge (n : ℤ) (G k : ℕ) :=
  9*2^k*height ((Index.numbering n+2)*(candidates n G).card)

theorem rejects (z : Index.Detects table f) (l : charge n G k<2*3^t) :
    Reject n G (shift f k) t := by
  intro m h y
  by_contra! r
  have w : Through f k t m := fun _ g => r _ g
  have q := z.2 (Index.numbering n) (code n m) k t
  rw [lookup_code h] at q
  apply l.not_ge
  exact (q y w).trans (Nat.mul_le_mul_left _ (mono_height (Nat.mul_le_mul_left _ (cheaper h))))

def Aim (f : ℕ → ℕ) (n : ℤ) :=
  ∃ G k t : ℕ, charge n G k<2*3^t ∧
    ∃ a b c d : ℤ, Row n a b c d ∧ Primitive a b c ∧ d≠0 ∧
      Cheap G a b c d ∧ Pass (shift f k) t a b c

theorem aim_iff (z : Index.Detects table f) : Aim f n ↔ Good n := by
  constructor
  · rintro ⟨G,k,t,l,a,b,c,d,q,p,dn,i,y⟩
    obtain ⟨x,u,_,h,w,_⟩ := detect (universal_shift z.1 k) (rejects z l) q p dn i y
    have un : u≠0 := by intro r;exact (q.nz dn).2.1 (by rw [w,r];decide)
    refine ⟨a,b,c,d,q,p,dn,(x:ℚ)/u,?_⟩
    rw [h,w]
    push_cast
    field_simp
  rintro ⟨a,b,c,d,q,p,dn,y⟩
  obtain ⟨x,u,v,h,w,e⟩ := q.ratio dn p y
  let G := Int.gcd d c
  let k := a.natAbs+b.natAbs+c.natAbs
  obtain ⟨t,l⟩ := pow_unbounded_of_one_lt (charge n G k) (by decide : 1<(3:ℕ))
  refine ⟨G,k,t,by omega,a,b,c,d,q,p,dn,.inr (.inr le_rfl),?_⟩
  intro i _
  have m := universal_shift z.1 k
  have s : a.natAbs+b.natAbs+c.natAbs ≤ shift f k 0 := z.1.mono.id_le k
  obtain ⟨an,bn,cn⟩ := q.nz dn
  rw [h,w,e] at s ⊢
  exact ⟨1,Index.late_initial m (by intro y;exact an (by simp [h,y])) (by omega) _,
    Index.late_initial m (by intro y;exact bn (by simp [w,y])) (by omega) _,
    Index.late_initial m (by intro y;exact cn (by simp [e,y])) (by omega) _⟩

theorem uniform (B : ℕ) :
    ∃ f : ℕ → ℕ, f 0=B ∧ Universal f ∧
      (∀ n G k t, charge n G k<2*3^t →
        ∀ a b c d : ℤ, Row n a b c d → Primitive a b c → d≠0 →
          (Cheap G a b c d ∨ d.natAbs^2≤G^3) → Pass (shift f k) t a b c → Cubes a b c) ∧
      ∀ n : ℤ, Aim f n ↔ Good n := by
  obtain ⟨f,y,z⟩ := Index.indexed table B
  refine ⟨f,y,z.1,?_,fun _ => aim_iff z⟩
  intro n G k t l a b c d q p dn i
  exact detect (universal_shift z.1 k) (rejects z l) q p dn (i.elim id (low p dn))

#print axioms rejects
#print axioms aim_iff
#print axioms uniform

end

end ThreeCubesResearch.VT.Menu

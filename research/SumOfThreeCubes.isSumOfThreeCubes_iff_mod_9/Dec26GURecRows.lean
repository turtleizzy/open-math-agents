import Dec26GURecBack

/-! Pull an arbitrary primitive terminal row back to the coefficients
n and 4. All three consecutive entries grow. -/
namespace ThreeCubesResearch.GURec.State

theorem go_shift {R : Type*} [CommRing R] (p : State R) (k : ℕ) :
    p.go (k+1)=p.next.go k := by
  rw [Nat.add_comm,go_add]
  rfl

def seed (a b e : ℤ) : State ℤ := ⟨a,b,e,e,b*e^3+e^3+a*b⟩

theorem seed_strong (a b : ℤ) {e : ℤ} (he : e=1 ∨ e= -1) : (seed a b e).Strong := by
  rcases he with rfl|rfl
  · refine ⟨?_,?_,?_,?_,le_rfl,Or.inl (by simp [seed])⟩ <;> simp [seed,Valid] <;> exact ⟨1,0,by ring⟩
  · refine ⟨?_,?_,?_,?_,le_rfl,Or.inl (by simp [seed])⟩ <;> simp [seed,Valid] <;> exact ⟨-1,0,by ring⟩

variable {p q : State ℤ}

theorem pull_path (ha : 0<p.a) (hb : 4≤p.b) (k : ℕ) (h : q.Strong)
    (ea : (p.go k).a=q.a) (eb : (p.go k).b=q.b) :
    ∃ r : State ℤ, r.Strong ∧ p.a=r.a ∧ p.b=r.b ∧ r.go k=q ∧
      |q.x|+(k:ℤ) ≤ |r.x| ∧ (0<k → |q.x|+(k:ℤ) ≤ |r.y|+1) ∧
      (1<k → |q.x|+(k:ℤ) ≤ |r.next.y|+2) ∧
      ∀ i : ℕ, i ≤ k → (r.go i).Strong := by
  induction k generalizing p with
  | zero => exact ⟨q,h,ea,eb,rfl,by simp,by simp,by simp,fun i hi => by
      have : i=0 := by omega
      subst i
      exact h⟩
  | succ k ih =>
    have pb : 0<p.b := by omega
    have ha' : 0<p.next.a := mul_pos ha pb
    have hb' : 4≤p.next.b := by
      change 4≤p.a*p.b*p.b
      exact hb.trans (le_mul_of_one_le_left pb.le (show 1≤p.a*p.b by
        have hh := mul_pos ha pb
        omega))
    rw [go_shift] at ea eb
    obtain ⟨⟨a,b,y,z,m⟩,r,eq₁,eq₂,eq,large,lo,_,path⟩ := ih ha' hb' ea eb
    change p.a*p.b=a at eq₁
    change p.a*p.b*p.b=b at eq₂
    subst a b
    obtain ⟨x,l,s,lt,en⟩ := back ha hb r
    refine ⟨⟨p.a,p.b,x,y,l⟩,s,rfl,rfl,by rw [go_shift,en];exact eq,?_,?_,?_,?_⟩
    · change |q.x|+((k+1:ℕ):ℤ) ≤ |x|
      change |q.x|+(k:ℤ) ≤ |y| at large
      omega
    · exact fun _ => by simpa [←add_assoc] using large
    · rw [en]
      intro h1
      have h2 := lo (by omega)
      change |q.x|+(k:ℤ) ≤ |z|+1 at h2
      change |q.x|+((k+1:ℕ):ℤ) ≤ |z|+2
      omega

    · intro i hi
      cases i with
      | zero => exact s
      | succ i =>
        rw [go_shift,en]
        exact path i (by omega)

theorem pull (ha : 0<p.a) (hb : 4≤p.b) (k : ℕ) (h : q.Strong)
    (ea : (p.go k).a=q.a) (eb : (p.go k).b=q.b) :
    ∃ r : State ℤ, r.Strong ∧ p.a=r.a ∧ p.b=r.b ∧ r.go k=q ∧
      |q.x|+(k:ℤ) ≤ |r.x| ∧ (0<k → |q.x|+(k:ℤ) ≤ |r.y|+1) ∧
      (1<k → |q.x|+(k:ℤ) ≤ |r.next.y|+2) := by
  obtain ⟨r,h,a,b,e,x,y,z,_⟩ := pull_path ha hb k h ea eb
  exact ⟨r,h,a,b,e,x,y,z⟩

#print axioms pull_path
#print axioms pull
end ThreeCubesResearch.GURec.State

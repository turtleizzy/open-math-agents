import Dec30VTQuadZero

/-! The signed union of the two linear and six quadratic obstructions. -/
namespace ThreeCubesResearch.VT.Ban

open Filter Topology Bridge.Reflect

set_option maxHeartbeats 2200000

def Cut (n : ℤ) :=
  Rise 3 n ∨ Rise (-3) n ∨
    Quad 1 n ∨ Quad (-1) n ∨ Quad 3 n ∨ Quad (-3) n ∨ Quad 9 n ∨ Quad (-9) n

theorem either {P Q : ℕ → Prop}
    (p : Tendsto (freq P) atTop (𝓝 0)) (q : Tendsto (freq Q) atTop (𝓝 0)) :
    Tendsto (freq (fun n => P n ∨ Q n)) atTop (𝓝 0) :=
  join_zero p q (fun _ h => h)

theorem cut_zero : Tendsto (freq (fun n : ℕ => Cut n)) atTop (𝓝 0) :=
  either (sparse three) (either (sparse neg_three)
  (either (quad_zero (d:=1) (by decide)) (either (quad_zero (d:= -1) (by decide))
  (either (quad_zero (d:=3) (by decide)) (either (quad_zero (d:= -3) (by decide))
  (either (quad_zero (d:=9) (by decide)) (quad_zero (d:= -9) (by decide))))))))

def Reach (n a b c : ℤ) :=
  ∃ x y z : ℤ, Path a b c (x^3) (y^3) (z^3) ∧ x^3+y^3+z^3=n

variable {n a b c i j k w x y z : ℤ}

theorem Path.append (u : Path a b c i j k) (v : Path i j k x y z) :
    Path a b c x y z := by
  induction v with
  | start => exact u
  | turn _ ih => exact ih.turn
  | flip _ ih => exact ih.flip
  | multiply _ f g h ih => exact ih.multiply f g h
  | move _ l f g h ih => exact ih.move l f g h

theorem Reach.before (h : Reach n i j k) (v : Path a b c i j k) : Reach n a b c := by
  obtain ⟨x,y,z,u,e⟩ := h
  exact ⟨x,y,z,v.append u,e⟩

theorem Reach.neg (h : Reach n a b c) : Reach (-n) a b c := by
  obtain ⟨x,y,z,u,e⟩ := h
  refine ⟨-x,-y,-z, u.multiply ?_ ?_ ?_,by rw [←e];ring⟩ <;> exact ⟨-1,by ring⟩

theorem line (i : n=3*w ∨ n= -(3*w)) (p : Pair (w+1) a b c) (h : Reach n a b c) :
    Cut n := by
  obtain ⟨x,y,z,r,s⟩ := h
  rcases i with rfl|rfl
  · exact .inr (.inl (rise ⟨-1,by ring⟩ p r s))
  exact .inl (rise ⟨-1,by ring⟩ p r s)

theorem quadratic (i : n=3*w ∨ n= -(3*w))
    (p : Pair (w^2-w+1) a b c) (h : Reach n a b c) : Cut n := by
  obtain ⟨x,y,z,r,s⟩ := h
  rcases i with rfl|rfl
  · exact .inr (.inr (.inl ⟨w,a,b,c,x,y,z,by ring,p,r,s⟩))
  exact .inr (.inr (.inr (.inl ⟨w,a,b,c,x,y,z,by ring,p,r,s⟩)))

theorem nine (i : n=w ∨ n= -w) (p : Pair ((9*w)^2-9*w+1) a b c)
    (h : Reach n a b c) : Cut n := by
  obtain ⟨x,y,z,r,s⟩ := h
  rcases i with rfl|rfl
  · exact .inr (.inr (.inr (.inr (.inl ⟨9*n,a,b,c,x,y,z,by ring,p,r,s⟩))))
  exact .inr (.inr (.inr (.inr (.inr (.inl ⟨9*w,a,b,c,x,y,z,by ring,p,r,s⟩)))))

theorem high (i : n=w ∨ n= -w) (p : Pair ((243*w)^2-243*w+1) a b c)
    (h : Reach n a b c) : Cut n := by
  obtain ⟨x,y,z,r,s⟩ := h
  rcases i with rfl|rfl
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨243*n,a,b,c,x,y,z,by ring,p,r,s⟩))))))
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨243*w,a,b,c,x,y,z,by ring,p,r,s⟩))))))

#print axioms cut_zero
#print axioms Reach.neg
#print axioms Path.append

end ThreeCubesResearch.VT.Ban

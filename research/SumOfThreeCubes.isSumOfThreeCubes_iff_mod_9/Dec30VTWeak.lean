import Dec30VTProtect

/-! Paths may change arbitrary coordinates provided each surviving prime still divides two. -/
namespace ThreeCubesResearch.VT.Ban

open Filter Topology Bridge.Reflect Bridge.Turn NX.Toric

set_option maxHeartbeats 2400000

variable {d n a b c k w : ℤ}

def Weak (d n a b c : ℤ) :=
  ∀ p : ℕ, p.Prime → ¬(p:ℤ)∣d → Pair p a b c → ∃ y : ZMod p, y^3=n

theorem Weak.test (i : Weak d n a b c) (h : Pair k a b c) : Test (3*d) k n :=
  fun p u j r => i p u (fun v => j (dvd_mul_of_dvd_right v _)) (h.down r)

theorem intercept (i : n=3*w ∨ n= -(3*w)) (h : Pair (w+1) a b c)
    (v : Weak d n a b c) : Escape (3*d) n := by
  have s {m : ℤ} (u : n-m∣3*(w+1)) : Linear (3*d) m n := by
    intro p g j r
    have l := (Nat.prime_iff_prime_int.mp g).dvd_or_dvd (r.trans u)
    exact v.test h p g j (l.resolve_left (fun o => j (dvd_mul_of_dvd_left o _)))
  rcases i with rfl|rfl
  · exact .inr (.inl (s ⟨1,by ring⟩))
  exact .inl (s ⟨-1,by ring⟩)

theorem lowV (i : n=3*w ∨ n= -(3*w))
    (p : Pair (w^2-w+1) a b c) (h : Weak d n a b c) : Escape (3*d) n := by
  have j := h.test p
  rcases i with rfl|rfl
  · exact .inr (.inr (.inl ⟨w,by ring,j⟩))
  exact .inr (.inr (.inr (.inl ⟨w,by ring,j⟩)))

theorem midV (i : n=w ∨ n= -w) (p : Pair ((9*w)^2-9*w+1) a b c)
    (h : Weak d n a b c) : Escape (3*d) n := by
  have j := h.test p
  rcases i with rfl|rfl
  · exact .inr (.inr (.inr (.inr (.inl ⟨9*n,by ring,j⟩))))
  exact .inr (.inr (.inr (.inr (.inr (.inl ⟨9*w,by ring,j⟩)))))

theorem upperV (i : n=w ∨ n= -w) (p : Pair ((243*w)^2-243*w+1) a b c)
    (h : Weak d n a b c) : Escape (3*d) n := by
  have j := h.test p
  rcases i with rfl|rfl
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨243*n,by ring,j⟩))))))
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨243*w,by ring,j⟩))))))

theorem Origin.escape (i : Origin n a b c) (r : Weak d n a b c) : Escape (3*d) n := by
  cases i with
  | @one w h i =>
    apply intercept i _ r
    exact .inr (.inr ⟨⟨-(v w)^2,by change -(w+1)*(v w)^2=_;ring⟩,⟨w+1,by change (w+1)^2=_;ring⟩⟩)
  | @two w h i =>
    apply intercept i _ r
    exact .inl ⟨⟨64*w^3*(w+1),by change 64*w^3*(w+1)^2=_;ring⟩,
      ⟨-(Bridge.Turn.q w)^2,by change -(w+1)*(Bridge.Turn.q w)^2=_;ring⟩⟩
  | @low w i =>
    apply intercept i _ r
    exact .inr (.inr ⟨⟨(w*(2-w))^3*Degree14.g w,by unfold Degree14.C Degree14.J;ring⟩,
      ⟨(w+1)*(Degree14.f w)^2,by unfold Degree14.A Degree14.H;ring⟩⟩)
  | @mid w f g i =>
    apply lowV i _ r
    exact .inr (.inr ⟨⟨-Degree42.V w*f*g,by unfold Degree42.C Degree42.V;ring⟩,
      ⟨w^3*f^2,by unfold Degree42.A Degree42.V;ring⟩⟩)
  | @upper w l p f g h i =>
    have j : Pair ((l*p*w)^2-l*p*w+1)
        (High.X w l p f) (High.Y l g) (Degree42.C (l*p*w) f g) :=
      .inr (.inr ⟨⟨-Degree42.V (l*p*w)*f*g,by unfold Degree42.C Degree42.V;ring⟩,
        ⟨(p*w)^3*f^2,by unfold High.X Degree42.V;ring⟩⟩)
    rcases frame h with e|e
    · apply midV i _ r
      rwa [←e]
    apply upperV i _ r
    rwa [←e]

def WeakHit (d n : ℤ) := ∃ a b c, Origin n a b c ∧ Weak d n a b c

theorem weak_zero (z : d≠0) : Tendsto (freq (fun n : ℕ => WeakHit d n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (escape_zero (d:=3*d) (by positivity)) (freq_nonneg _) (freq_mono ?_)
  rintro n ⟨a,b,c,h,i⟩
  exact h.escape i

#print axioms Origin.escape
#print axioms weak_zero

end ThreeCubesResearch.VT.Ban

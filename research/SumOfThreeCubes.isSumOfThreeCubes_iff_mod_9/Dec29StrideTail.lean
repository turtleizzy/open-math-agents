import Dec29StrideTurns
import Dec29StrideBridge

/-! Every sufficiently late triple of step vectors lies in a plane, without a restriction on the gaps. -/
namespace ThreeCubesResearch.Stride

variable {s : Path} {J L : ℕ} {n : ℤ} {a b c : Vec}

theorem det_rotate (a b c : Vec) : det a b c=det b c a := by
  simp [det,cross,dot];ring

theorem Ready.tail (w : Ready s n J) (large : 1000000*J ≤ L) (i j k : ℕ)
    (hi : L≤ i) (hj : L≤ j) (hk : L≤ k) :
    det (s.step i) (s.step j) (s.step k)=0 := by
  have all (B : ℕ) : ∀ i j k : ℕ, L≤ i → L≤ j → L≤ k → i< B → j< B → k< B →
      det (s.step i) (s.step j) (s.step k)=0 := by
    induction B with
    | zero => intros;omega
    | succ B ih =>
      have top (p q : ℕ) (lp : L≤ p) (lq : L≤ q) (pB : p≤ B) (qB : q≤ B) :
          det (s.step p) (s.step q) (s.step B)=0 := by
        rcases pB.eq_or_lt with u|u
        · rw [u,in_plane_left]
        rcases qB.eq_or_lt with v|v
        · rw [v,in_plane_right]
        by_cases z : cross (s.step p) (s.step q)=0
        · simp [det,z,dot]
        obtain ⟨a,b,la,ab,bk,d,idle,par⟩ := last_turn lp lq u v z
        exact det_transfer d (ih p q a lp lq la u v (by omega))
          (ih p q b lp lq (by omega) u v bk)
          (w.bridge (by omega) ab (w.gap (by omega) ab idle) bk d par)
      intro p q u lp lq lu pb qb ub
      by_cases tu : u=B
      · subst u
        exact top p q lp lq (by omega) (by omega)
      by_cases tp : p=B
      · subst p
        rw [det_rotate]
        exact top q u lq lu (by omega) (by omega)
      by_cases tq : q=B
      · subst q
        rw [det_rotate,det_rotate]
        exact top u p lu lp (by omega) (by omega)
      exact ih p q u lp lq lu (by omega) (by omega) (by omega)
  exact all (i+j+k+1) i j k hi hj hk (by omega) (by omega) (by omega)

#print axioms Ready.tail

end ThreeCubesResearch.Stride

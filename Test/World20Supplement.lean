import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

/-! 第20回の補助教材。通常の帰納法、係数の変更、紙の課題の検算と公理の確認。 -/

example (n : ℕ) : ∀ a b : TextII.BitSeq, TextII.ternary a = TextII.ternary b → a n = b n := by
  induction n with
  | zero => exact TextII.headEq
  | succ n ih => exact TextII.digitEqStep n ih

example : Function.Injective (fun s : TextII.BitSeq => (1 / 2 : ℝ) * TextII.ternary s) := by
  intro a b h
  change (1 / 2 : ℝ) * TextII.ternary a = (1 / 2 : ℝ) * TextII.ternary b at h
  apply TextII.ternaryInj
  linarith

namespace TextII.World20

/-! 第8問。4 行の例で反転後の先頭を調べます。
    表示の外は任意なので、例では第 4 行以降をすべて 0 とします。 -/
def rows : ℕ → BitSeq
  | 0 => zeroSeq
  | 1 => fun _ => true
  | 2 => alternatingSeq
  | 3 => fun n => !alternatingSeq n
  | _ => zeroSeq

example : [diagonal rows 0, diagonal rows 1, diagonal rows 2, diagonal rows 3] =
    [true, false, true, true] := by
  decide

example (n : ℕ) : diagonal rows ≠ rows n := diagonalNe rows n

-- ある位置 N 以降がすべて 0 になる列を考えます。
def eventuallyZero (s : BitSeq) : Prop := ∃ N, ∀ n ≥ N, s n = false

-- 長さ N の語を位置 N 以降がすべて 0 の列に延長します。
def zeroExtend (N : ℕ) (w : Fin N → Bool) : BitSeq :=
  fun n => if h : n < N then w ⟨n, h⟩ else false

-- N を固定すると候補は有限です。第19回の可算和を用います。
example : {s : BitSeq | eventuallyZero s}.Countable := by
  have hrows : ∀ N, (Set.range (zeroExtend N)).Countable := by
    intro N
    exact countableRange (zeroExtend N)
  apply (Set.countable_iUnion hrows).mono
  intro s hs
  obtain ⟨N, hN⟩ := hs
  refine Set.mem_iUnion.mpr ⟨N, ?_⟩
  refine ⟨fun i => s i.val, ?_⟩
  funext n
  by_cases hn : n < N
  · simp [zeroExtend, hn]
  · simp [zeroExtend, hn, hN n (le_of_not_gt hn)]

-- この集合のすべての列が表に載っていれば、反転後の列はこの集合の外にあります。
example (f : ℕ → BitSeq) (covers : ∀ s, eventuallyZero s → ∃ n, f n = s) :
    ¬ eventuallyZero (diagonal f) := by
  intro h
  obtain ⟨n, hn⟩ := covers _ h
  exact diagonalNe f n hn.symm

/-! 第30問。先頭が 1 であることに注意します。 -/
def onesFirst : BitSeq := fun n => decide (n % 2 = 0)

example : ternary onesFirst = 3 / 4 := by
  have htt : tailSeq (tailSeq onesFirst) = onesFirst := by
    funext n
    simp only [tailSeq, onesFirst]
    rw [show (n + 1 + 1) % 2 = n % 2 by omega]
  have h := headTail onesFirst
  have hh := headTail (tailSeq onesFirst)
  rw [htt] at hh
  have h0 : digit (onesFirst 0) = 1 := by norm_num [digit, onesFirst]
  have h1 : digit (tailSeq onesFirst 0) = 0 := by norm_num [digit, tailSeq, onesFirst]
  rw [h0] at h
  rw [h1] at hh
  linarith

-- 二進小数 0.0111… の値は 0.1000… の値と同じです。
example : (∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2) ^ n) = 1 / 2 := by
  rw [geometricTotal (1 / 4) (r := 1 / 2) (by norm_num) (by norm_num)]
  norm_num

/-! 第44問。自然数からの単射と逆向きの番号付けの不可能性を組み合わせます。 -/
example : SizeLT ℕ (Set ℕ) := by
  constructor
  · apply sizeLEOfInj (fun n : ℕ => ({n} : Set ℕ))
    intro m n h
    have hm : m ∈ ({m} : Set ℕ) := rfl
    change ({m} : Set ℕ) = {n} at h
    rw [h] at hm
    exact Set.mem_singleton_iff.mp hm
  · have hnc : ¬ Countable (Set ℕ) :=
      notCountableOfInj bitsSetEquiv bitsSetEquiv.injective bitSeqNotCountable
    rintro ⟨e⟩
    exact hnc (countableOfInj e.symm e.symm.injective)

end TextII.World20

-- 第7問までは公理に依存しません。第8問は第19回の列挙の定理を経由します。
#print axioms TextII.diagonalEntryNe
#print axioms TextII.diagonalNe
#print axioms TextII.noSurjBitSeq
#print axioms TextII.countableIffEnumeration
#print axioms TextII.bitSeqNotCountable
#print axioms TextII.ternaryInj
#print axioms TextII.realsNotCountable
#print axioms TextII.rationalIrrationalUnion
#print axioms TextII.irrationalRealsNotCountable
#print axioms TextII.setToBits
#print axioms TextII.bitsSetEquiv
#print axioms TextII.diagonalSet

import Game.Topics.CantorTheorem

open Set

universe cantorU

/-! # 第21回　Cantor の定理を確かめる

第8問は同値の向きを使い分ける証明と Mathlib の定理を、
第33問は二方向の単射から全単射を得る証明と、下の直接証明を比べられます。
`lake env lean Test/World21Supplement.lean` で末尾の公理の一覧も確認できます。
-/

namespace World21

/-! ## 第8問　全射の否定 -/

example {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  intro hf
  let D : Set α := {a | a ∉ f a}
  rcases hf D with ⟨d, hd⟩
  have hi : d ∈ D ↔ d ∉ f d := by rfl
  rw [hd] at hi
  have hn : d ∉ D := by
    intro hm
    exact (hi.mp hm) hm
  exact hn (hi.mpr hn)

example {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  exact Function.cantor_surjective f

/-! ## 第33問の別解　Schröder–Bernstein の定理を使う方法 -/

example (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  intro h
  have heq := TextII.sizeLEAntisymm (TextII.cantorSizeLE α) h
  exact TextII.cantorNoEquiv α heq

/-! ## 第8問の紙の課題　行番号より大きい数を集める表 -/

def above (n : ℕ) : Set ℕ := {m | m > n}

theorem selfInDiagonal (n : ℕ) : n ∈ TextII.cantorDiagonal above := by
  change ¬ n > n
  exact Nat.lt_irrefl n

example : TextII.cantorDiagonal above = Set.univ := by
  ext n
  exact ⟨fun _ => Set.mem_univ n, fun _ => selfInDiagonal n⟩

-- 各行との違いは、行番号 n の列だけで確認できます。
example (n : ℕ) : TextII.cantorDiagonal above ≠ above n := by
  intro h
  have hn := selfInDiagonal n
  rw [h] at hn
  exact Nat.lt_irrefl n hn

/-! ## 第28問の紙の課題　行の集合を使って二値列の反転を読む -/

-- この二行では false だけを見ても両方との違いが分かります。
example (b : Bool) : false ∈ TextII.cantorTwoMap b ∧
    false ∉ TextII.cantorDiagonal TextII.cantorTwoMap := by
  cases b <;> simp [TextII.cantorTwoMap, TextII.cantorDiagonal]

def rows (b : ℕ → TextII.BitSeq) (n : ℕ) : Set ℕ := TextII.bitsToSet (b n)

-- 第20回第43問の右辺が、定義どおり第21回の対角集合になります。
theorem bitsDiagonal (b : ℕ → TextII.BitSeq) :
    TextII.bitsToSet (TextII.diagonal b) = TextII.cantorDiagonal (rows b) := by
  exact TextII.diagonalSet b

-- 表の任意の行との不一致を、第21回第6問から取り出します。
example (b : ℕ → TextII.BitSeq) (n : ℕ) : TextII.diagonal b ≠ b n := by
  intro h
  have he := congrArg TextII.bitsToSet h
  rw [bitsDiagonal] at he
  exact TextII.cantorDiagonalNe (rows b) n he

/-! ## 第33問の紙の課題　復号写像を作らずに単射を否定する

d = i D とします。d ∈ D の証人 S から i S = i D を得ます。
単射性を使うのは S = D と結論するときです。逆向きには D 自身を証人にします。
-/

def directDiagonal {α : Type*} (i : Set α → α) : Set α :=
  {x | ∃ S : Set α, i S = x ∧ x ∉ S}

theorem directNoInj {α : Type*} (i : Set α → α) : ¬ Function.Injective i := by
  intro hi
  let D := directDiagonal i
  let d := i D
  have hn : d ∉ D := by
    intro hd
    -- 矛盾を導くときにも hd が要るので、同じ証明に別名を付けてから分解します。
    have hmem := hd
    rcases hmem with ⟨S, hs, hnot⟩
    have he : S = D := hi hs
    rw [he] at hnot
    exact hnot hd
  -- hn が得られたので、D 自身を使って d ∈ D を証明できます。
  have hd : d ∈ D := ⟨D, rfl, hn⟩
  exact hn hd

theorem directNoEmbedding (α : Type*) : ¬ TextII.SizeLE (Set α) α := by
  intro h
  rcases h with ⟨e⟩
  exact directNoInj e e.injective

/-! ## どの公理を使ったか

この出力は書いた証明と参照先をたどった結果です。特に、復号写像や
`Fintype.card` の計算で現れる `Classical.choice` が、同じ結論を得る
すべての証明に必要だという意味にはなりません。直接証明と比較してください。
-/
#print axioms TextII.cantorNegOfIff
#print axioms TextII.cantorNotIffNot
#print axioms TextII.cantorDiagonalNe
#print axioms TextII.cantorMissingRange
#print axioms TextII.cantorNoSurj
#print axioms TextII.cantorStrict
#print axioms TextII.cantorTwoCard
#print axioms TextII.cantorBoolNoEquivByCard
#print axioms TextII.cantorDecode
#print axioms TextII.cantorNoReverseInj
#print axioms TextII.cantorNoReverseEmbedding
#print axioms World21.directNoInj
#print axioms World21.directNoEmbedding

end World21

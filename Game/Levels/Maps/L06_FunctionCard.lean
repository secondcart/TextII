import Game.Topics.Maps

World "Maps"
Level 6
Title "有限型間の写像の個数"

Introduction "入力 m 個それぞれに n 個の出力を独立に選べるので、写像は n^m 個です。今回は既存定理を使います。"

/-- 有限型間の写像の個数。表示された命題を証明してください。 -/
Statement (m n : ℕ) : Fintype.card (Fin m → Fin n) = n ^ m := by
  Hint "写像の数の公式と有限型の要素数の公式を用いて簡約します。"
  Hint (hidden := true) "入力例：`simp only [Fintype.card_fun, Fintype.card_fin]`。変数名は画面に合わせてください。"
  simp only [Fintype.card_fun, Fintype.card_fin]

NewTheorem Fintype.card_fun

Conclusion "冪集合の数え方と同じ選択の原理です。\n\n### 証明の流れとLeanの対応\n1. 指定された規則で式を簡約する。 写像の数の公式と有限型の要素数の公式を用いて簡約します。 Lean：`simp only [Fintype.card_fun, Fintype.card_fin]`"

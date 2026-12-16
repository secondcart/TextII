import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 13
Title "順序対は順番を区別する"

Introduction "
(1, 2) と (2, 1) が等しいと仮定すると、第一成分が等しくなり矛盾します。

途中で `1 = 2` が分かると、どの条件に使えるでしょうか。
"

/-- 順序対は順番を区別する。 -/
Statement : ((1, 2) : ℕ × ℕ) ≠ (2, 1) := by
  Hint (strict := true) "二つの順序対が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "第一成分を取り出す関数を等号に適用し、1 = 2 を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : (1 : ℕ) = 2 := congrArg (fun p : ℕ × ℕ => p.1) {h}`"
  have hbad : (1 : ℕ) = 2 := congrArg (fun p : ℕ × ℕ => p.1) h
  Hint (strict := true) "自然数 1 と 2 の等号は成立しないため矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {hbad}`"
  norm_num at hbad

NewTheorem TextII.pairEqIff

Conclusion "
### 証明を振り返る
(1, 2) と (2, 1) が等しければ第一成分も等しく、1 = 2 となります。順序対では成分の位置が情報の一部です。
"

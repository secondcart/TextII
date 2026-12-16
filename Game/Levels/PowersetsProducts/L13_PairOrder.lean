import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 13
Title "順序対は順番を区別する"

Introduction "(1, 2) と (2, 1) が等しいと仮定すると、第一成分が等しくなり矛盾します。"

/-- 順序対は順番を区別する。表示された命題を証明してください。 -/
Statement : ((1, 2) : ℕ × ℕ) ≠ (2, 1) := by
  Hint "二つの順序対が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "第一成分を取り出す関数を等号に適用し、1 = 2 を得ます。"
  Hint (hidden := true) "入力例：`have hbad : (1 : ℕ) = 2 := congrArg (fun p : ℕ × ℕ => p.1) h`。変数名は画面に合わせてください。"
  have hbad : (1 : ℕ) = 2 := congrArg (fun p : ℕ × ℕ => p.1) h
  Hint "自然数 1 と 2 の等号は成立しないため矛盾します。"
  Hint (hidden := true) "入力例：`norm_num at hbad`。変数名は画面に合わせてください。"
  norm_num at hbad

NewTheorem TextII.pairEqIff

Conclusion "一般の順序対は、成分を入れ替えると異なる対象になります。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの順序対が等しいと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 第一成分を取り出す関数を等号に適用し、1 = 2 を得ます。 Lean：`have hbad : (1 : ℕ) = 2 := congrArg (fun p : ℕ × ℕ => p.1) h`\n3. 具体的な数値を計算する。 自然数 1 と 2 の等号は成立しないため矛盾します。 Lean：`norm_num at hbad`"

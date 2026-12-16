import Game.Topics.Relations

World "Relations"
Level 13
Title "自然数の順序：対称性の反例"

Introduction "
1 ≤ 2 は真ですが、2 ≤ 1 は偽です。対称性を仮定すると矛盾することを示します。

途中で `TextII.leRel 1 2` が分かると、どの条件に使えるでしょうか。
"

/-- 自然数の順序：対称性の反例。 -/
Statement : ¬ TextII.RelSymm TextII.leRel := by
  Hint (strict := true) "対称性が成立すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "{h} を任意の a,b に関する含意に展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelSymm at {h}`"
  unfold TextII.RelSymm at h
  Hint (strict := true) "途中で使う `TextII.leRel 1 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h12 : TextII.leRel 1 2 := Nat.le_succ 1`"
  have h12 : TextII.leRel 1 2 := Nat.le_succ 1
  Hint (strict := true) "{h} に 1,2 と {h12} を渡し、逆向きの関係を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have h21 : TextII.leRel 2 1 := {h} 1 2 {h12}`"
  have h21 : TextII.leRel 2 1 := h 1 2 h12
  Hint (strict := true) "{h21} を不等式に変換します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (2 : ℕ) ≤ 1 at {h21}`"
  change (2 : ℕ) ≤ 1 at h21
  Hint (strict := true) "2 ≤ 1 は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {h21}`"
  norm_num at h21

NewTheorem Nat.le_succ

Conclusion "
### 証明を振り返る
1 ≤ 2 は真ですが、逆向きの 2 ≤ 1 は偽です。対称性はすべての組を対象にするため、一組の反例で否定できます。
"

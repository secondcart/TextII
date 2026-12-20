import Game.Topics.Relations

World "Relations"
Level 13
Title "自然数の順序：対称性の反例"

Introduction "
自然数の順序で、二つの数を入れ替えても不等式は必ず成り立つでしょうか。対称性を仮定し、逆向きにすると成り立たない組を探しましょう。
"

/-- 自然数の順序：対称性の反例。 -/
Statement : ¬ TextII.RelSymm TextII.leRel := by
  Hint "対称性が成立すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "対称性の仮定 {h} を開き、どんな組に使えるか確かめます。"
  Hint (hidden := true) "入力例　`unfold TextII.RelSymm at {h}`"
  unfold TextII.RelSymm at h
  Hint (strict := true) "小さい順に並べた異なる自然数を選びましょう。ある数とその次の数の不等式を示す定理はありますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h12 : TextII.leRel 1 2 := Nat.le_succ 1`"
  have h12 : TextII.leRel 1 2 := Nat.le_succ 1
  Hint (strict := true) "対称性 {h} に選んだ組と順方向の証明を渡すと、何が従いますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h21 : TextII.leRel 2 1 := {h} 1 2 {h12}`"
  have h21 : TextII.leRel 2 1 := h 1 2 h12
  Hint "逆向きに得た関係を、自然数の不等式に読み替えましょう。"
  Hint (hidden := true) "入力例　`change (2 : ℕ) ≤ 1 at {h21}`"
  change (2 : ℕ) ≤ 1 at h21
  Hint "逆向きの不等式を数値計算で確かめると、どんな矛盾が出ますか。"
  Hint (hidden := true) "入力例　`norm_num at {h21}`"
  norm_num at h21

NewTheorem Nat.le_succ

Conclusion "
### 証明を振り返る
1 ≤ 2 は真ですが、逆向きの 2 ≤ 1 は偽です。対称性はすべての組を対象にするため、一組の反例で否定できます。
"

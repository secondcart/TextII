import Game.Topics.Relations

World "Relations"
Level 25
Title "反対称性の反例"

Introduction "
0 と 2 は異なりますが差はどちら向きも偶数です。

途中で `TextII.evenDiff 0 2` が分かると、どの条件に使えるでしょうか。
"

/-- 反対称性の反例。 -/
Statement : ¬ TextII.RelAntisymm TextII.evenDiff := by
  Hint (strict := true) "反対称性を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "{h} の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelAntisymm at {h}`"
  unfold TextII.RelAntisymm at h
  Hint (strict := true) "途中で使う `TextII.evenDiff 0 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩`"
  have h02 : TextII.evenDiff 0 2 := ⟨-1, rfl⟩
  Hint (strict := true) "途中で使う `TextII.evenDiff 2 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩`"
  have h20 : TextII.evenDiff 2 0 := ⟨1, rfl⟩
  Hint (strict := true) "反対称性 {h} に二つの関係を渡すと 0 = 2 が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad : (0 : ℤ) = 2 := {h} 0 2 {h02} {h20}`"
  have hbad : (0 : ℤ) = 2 := h 0 2 h02 h20
  Hint (strict := true) "0 = 2 は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {hbad}`"
  norm_num at hbad

NewTheorem TextII.evenDiffSymm

Conclusion "
### 紙の証明
0 と 2 を取ります。差は一方が −2、他方が 2 なので、両方向の関係が成り立ちます。しかし 0 と 2 は等しくないので反対称性が破れます。
"

import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 17
Title "単射性の準備：両方とも中側"

Introduction "
星印の集合の内側では f、外側では g の逆向きの対応を使います。入力が別々の側にあるときに衝突が起こらない理由が鍵です。

両方が A* の中にある場合、f の単射性で入力を区別できます。
"

/-- 単射性の準備：両方とも中側。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∈ TextII.sbStar f g) (heq : TextII.sbMap f g a = TextII.sbMap f g b) : a = b := by
  Hint (strict := true) "二つの値を {f} の値に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.sbInside {f} {g} {a} {ha}, TextII.sbInside {f} {g} {b} {hb}] at {heq}`"
  rw [TextII.sbInside f g a ha, TextII.sbInside f g b hb] at heq
  Hint (strict := true) "目標は `{a} = {b}` です。{f} の単射性を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hf} {heq}`"
  exact hf heq

NewTheorem TextII.sbOutside

Conclusion "
### 紙の証明
二つの入力が星印の集合の内側にあるので、どちらの出力も f によって計算される。仮定の出力の等式は f(a) = f(b) に直せる。f は単射だから a = b である。
"

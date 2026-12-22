import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 30
Title "自然数の組は可算無限"

Introduction "
第25問と第29問から得た `TextII.diagEquiv` で、自然数の組を一本の列にできますか。第17問と同じように、対応の向きを確かめます。
"

/-- 自然数の組は可算無限。 -/
Statement : TextII.CountablyInfinite (ℕ × ℕ) := by
  Hint "対角線の全単射を逆向きに利用します。"
  Hint (hidden := true) "入力例　`exact ⟨TextII.diagEquiv.symm⟩`"
  exact ⟨TextII.diagEquiv.symm⟩

NewDefinition TextII.diagEquiv
NewTheorem TextII.diagSurj

Conclusion "
### 紙の証明
各対角線に入る前に使った番号を三角数で数え、そこに第一成分を足します。第25問で単射性、第29問で全射性が分かったので、逆向きに読むとすべての組が一度ずつ現れます。Lean では `Equiv.ofBijective` から逆向きの対応を得ています。

### 紙で考える課題
番号 0 から 14 までの組 (a, b) を対角線ごとに書き出してください。次に、三角数から番号 20 の組を逆算しましょう。途中の番号を全部書かずに求められますか。
"

import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 14
Title "半順序の反例：逆方向は順序を保たない"

Introduction "
順序を保つことは、入力での比較から出力での比較を導くことです。逆に出力から入力へ戻るには何が必要か、半順序と全順序を比べます。

恒等写像は全単射ですが、比較不能な元がある半順序では逆方向まで保存するとは限りません。
"

/-- 半順序の反例：逆方向は順序を保たない。 -/
Statement : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder (fun x => x) := by
  Hint (strict := true) "逆方向も順序を保つと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "falseからtrueへの関係を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩`"
  have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩
  Hint (strict := true) "保存の仮定を適用します。途中で使う `TextII.eqOrder ((fun x => x) false) ((fun x => x) true)` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad := {h} false true {hft}`"
  have hbad := h false true hft
  Hint (strict := true) "異なる真理値の等号は不可能です。"
  Hint (hidden := true) (strict := true) "入力例　`cases {hbad}`"
  cases hbad

NewTheorem TextII.idPreservesOrder

Conclusion "
### 証明を振り返る
鎖では false ≤ true ですが、等号だけの順序ではこの二元を比較できません。値を変えない全単射でも逆向きの順序保存は破れます。
"

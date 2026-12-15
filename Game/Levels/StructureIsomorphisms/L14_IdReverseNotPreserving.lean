import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 14
Title "半順序の反例：逆方向は順序を保たない"

Introduction "恒等写像は全単射ですが、比較不能な元がある半順序では逆方向まで保存するとは限りません。"

/-- 半順序の反例：逆方向は順序を保たない。 -/
Statement : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder (fun x => x) := by
  Hint "逆方向も順序を保つと仮定します。"
  intro h
  Hint "falseからtrueへの関係を作ります。"
  have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩
  Hint "保存の仮定を適用します。"
  have hbad := h false true hft
  Hint "等号だけの関係を展開します。"
  change false = true at hbad
  Hint "異なる真理値の等号は不可能です。"
  cases hbad

NewTheorem TextII.idPreservesOrder

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"

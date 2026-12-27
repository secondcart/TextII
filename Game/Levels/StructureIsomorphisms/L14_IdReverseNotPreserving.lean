import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 14
Title "鎖から逆にたどると順序を保たない"

Introduction "
第13問の恒等写像を逆にたどると、鎖にある比較はすべて等号だけの順序に戻るでしょうか。
"

/-- 鎖から逆にたどると順序を保たない。 -/
Statement : ¬ TextII.RelPreserving TextII.chainOrder TextII.eqOrder id := by
  Hint "逆向きにも比較が保たれると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "鎖にだけある、異なる二元の比較を一つ取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩`"
  have hft : TextII.chainOrder false true := Or.inr ⟨rfl, rfl⟩
  Hint (strict := true) "その比較に仮定を適用すると、等号だけの順序で何が言えますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hbad := {h} false true {hft}`"
  have hbad := h false true hft
  Hint "異なる二元が等しいという結論から矛盾を導きましょう。"
  Hint (hidden := true) "入力例　`cases {hbad}`"
  cases hbad

NewTheorem TextII.idPreservesOrder

Conclusion "
### 証明を振り返る
`false` から `true` への比較は等号だけの順序にはありません。第13問の全単射は順序を保ちますが、反映しません。
"

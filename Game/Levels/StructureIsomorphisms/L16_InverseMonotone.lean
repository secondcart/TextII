import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 16
Title "全順序からの単調な全単射とその逆写像"

Introduction "
第15問の単射がさらに全射であれば、逆写像が順序を保つことをどう示せるでしょうか。

`e : α ≃ β` として、`β` の二元を `e.symm` で戻したときの比較を考えます。
"

/-- 全順序からの単調な全単射とその逆写像。 -/
Statement {α β : Type*} [LinearOrder α] [PartialOrder β] (e : α ≃ β) (hm : Monotone e) : Monotone e.symm := by
  Hint "終域の二元と、その間の比較を受け取ります。"
  Hint (hidden := true) "入力例　`intro u v huv`"
  intro u v huv
  Hint "戻した二元を比較するため、第15問の反映の定理を使いましょう。"
  Hint (hidden := true) "入力例　`apply TextII.reflectsOrder {e} {e}.injective {hm}`"
  apply TextII.reflectsOrder e e.injective hm
  Hint "行って戻る合成のうち、`e` が外側にある二つの式を簡約します。"
  Hint (hidden := true) "入力例　`rw [{e}.apply_symm_apply {u}, {e}.apply_symm_apply {v}]`"
  rw [e.apply_symm_apply u, e.apply_symm_apply v]
  Hint "残った比較は最初に受け取ったものです。"
  Hint (hidden := true) "入力例　`exact {huv}`"
  exact huv

NewTheorem TextII.reflectsOrder

Conclusion "
### 証明を振り返る
終域で `u ≤ v` なら、`e (e.symm u) ≤ e (e.symm v)` です。第15問の反映により `e.symm u ≤ e.symm v` が得られます。

### 紙で考える課題
`Bool` に入れた `TextII.eqOrder` と `TextII.chainOrder` のハッセ図を描きましょう。第13・14問の恒等写像で、片方の向きだけが順序を保つのはなぜですか。第15問で定義域の全順序性をどこで使ったかも説明してください。
"

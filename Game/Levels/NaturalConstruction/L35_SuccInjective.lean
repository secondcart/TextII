import Game.Doc.Support
import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 35
Title "Peano の性質を示す　後者写像は単射"

Introduction "
第34問で `x` と `y` の役割を交換すると、二つの対象が互いに属し合います。このような二元循環を禁じれば、後者から元を一意に復元できるでしょうか。

`Ne.symm hn` は `hn : x ≠ y` の向きを反転して `y ≠ x` を与えます。
"

/-- Peano の性質を示す　後者写像は単射。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hCycle : ∀ x y : U, ¬ (E x y ∧ E y x)) : Function.Injective s := by
  Hint "単射性の定義に従い、二つの対象と後者の等式を受け取ります。"
  Hint (hidden := true) "入力例　`intro x y h`"
  intro x y h
  Hint "背理法のために、もとの対象が異なると仮定します。"
  Hint (hidden := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "第34問に後者の等式と不等の仮定を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`have hxy : {E} {x} {y} := TextII.succEqualMem {E} {s} {hs} {x} {y} {h} {hn}`"
  have hxy : E x y := TextII.succEqualMem E s hs x y h hn
  Hint (strict := true) "等式と不等の両方を反転し、第34問を逆の順序でも使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hyx : {E} {y} {x} := TextII.succEqualMem {E} {s} {hs} {y} {x} {h}.symm (Ne.symm {hn})`"
  have hyx : E y x := TextII.succEqualMem E s hs y x h.symm (Ne.symm hn)
  Hint "二方向の所属を組にすると `{hCycle}` を適用できます。"
  Hint (hidden := true) "入力例　`exact {hCycle} {x} {y} ⟨{hxy}, {hyx}⟩`"
  exact hCycle x y ⟨hxy, hyx⟩

NewTheorem Ne.symm TextII.setSuccInjective
DisabledTheorem TextII.setSuccInjective

Conclusion "
### 証明を振り返る
一般の型 `U` で `x = y` を得るため、`by_contra` で排中律を使いました。異なると仮定すると、第34問を二方向に使って `E x y` と `E y x` を得ます。これは `hCycle` に反するので、後者が等しければもとの対象も等しくなります。
"

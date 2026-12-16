import Game.Topics.NaturalConstruction

open Set
open scoped Classical

World "NaturalConstruction"
Level 35
Title "Peanoの性質：後者写像は単射"

Introduction "
第17回の succInjective は Nat.succ の単射性でした。今回は抽象的な後者の単射性なので setSuccInjective と名付けます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- Peanoの性質：後者写像は単射。 -/
Statement {U : Type*} (E : U → U → Prop) (s : U → U) (hs : TextII.SuccMapSpec E s) (hCycle : ∀ x y : U, ¬ (E x y ∧ E y x)) : Function.Injective s := by
  Hint (strict := true) "二つの後者が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro x y h`"
  intro x y h
  Hint (strict := true) "{x} と {y} が異なると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "後者の等号から {x} は {y} に属します。"
  Hint (hidden := true) (strict := true) "入力例　`have hxy : {E} {x} {y} := TextII.succEqualMem {E} {s} {hs} {x} {y} {h} {hn}`"
  have hxy : E x y := TextII.succEqualMem E s hs x y h hn
  Hint (strict := true) "逆方向の所属も同じ補題から得ます。途中で使う `{E} {y} {x}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hyx : {E} {y} {x} := TextII.succEqualMem {E} {s} {hs} {y} {x} {h}.symm (fun heq => {hn} heq.symm)`"
  have hyx : E y x := TextII.succEqualMem E s hs y x h.symm (fun heq => hn heq.symm)
  Hint (strict := true) "二元の所属循環は禁止されているので矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hCycle} {x} {y} ⟨{hxy}, {hyx}⟩`"
  exact hCycle x y ⟨hxy, hyx⟩

NewTheorem TextII.succEqualMem

Conclusion "
### 証明を振り返る
異なる二元の後者が等しければ、後者の所属条件から元の二元が互いに属し合います。二元循環を禁止する仮定に反するので元は一致します。
"

import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 37
Title "三元集合と二元集合"

Introduction "
有限集合から自分自身への写像では、一対一に割り当てて漏れを作ることはできません。自然数の後者写像と比べましょう。

三つの相異なる元を Fin 3、二つを Fin 2 として表します。
"

/-- 三元集合と二元集合。 -/
Statement : ¬ Nonempty (Fin 3 ≃ Fin 2) := by
  Hint (strict := true) "全単射が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "その全単射を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "要素数の一意性から番号の個数が等しいことを得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have heq : (3 : ℕ) = 2 := TextII.finEquivSize 3 2 {e}`"
  have heq : (3 : ℕ) = 2 := TextII.finEquivSize 3 2 e
  Hint (strict := true) "矛盾する数値の等号を処理します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {heq}`"
  norm_num at heq

NewTheorem TextII.posNatInfinite

Conclusion "
### 紙の証明
全単射があると仮定すると、有限集合の要素数の一意性より 3 = 2 となる。これは不可能なので、三つの番号と二つの番号を一対一に過不足なく対応させることはできない。
"

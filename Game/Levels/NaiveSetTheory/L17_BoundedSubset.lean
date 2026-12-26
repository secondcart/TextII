import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 17
Title "R(A) は A の部分集合"

Introduction "
第2問では、絞り込むと元が増えないことを示しました。所属を `E` で表した場合にも、同じ議論ができますか。

`TextII.ObjectSubset E R A` は `∀ x, E x R → E x A` の略です。
"

/-- R(A) は A の部分集合。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A := by
  Hint "`{R}` 自身を調べる前に、`{R}` に属する任意の対象とその所属の証明を受け取りましょう。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "`{hx}` を `{hR} {x}` の順方向に渡すと、`{x}` について二つのことが分かります。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {E} {x} {A} ∧ ¬ {E} {x} {x} := ({hR} {x}).mp {hx}`"
  have h : E x A ∧ ¬ E x x := (hR x).mp hx
  Hint "`{h}` のうち、`{x}` が範囲に入っていると示す成分を取り出します。"
  Hint (hidden := true) "入力例　`exact {h}.1`"
  exact h.1

NewDefinition TextII.ObjectSubset

NewTheorem TextII.boundedRussellSubset
DisabledTheorem TextII.boundedRussellSubset

Conclusion "
### 紙の証明
`R` の元 `x` を任意に取ります。限定された条件から、`x` は `A` に属し、かつ自分自身には属しません。前半を使うと、`R` のどの元も `A` に属すると分かります。これが `R ⊆ A` です。
"

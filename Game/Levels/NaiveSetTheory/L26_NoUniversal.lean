import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 26
Title "限定された集合形成から普遍集合を否定する"

Introduction "
第15問のような普遍集合 `V` があるとします。`V` の中だけで Russell の条件を使えば、矛盾を避けられるでしょうか。

今回は `hSep` として、どの `A` についても限定条件を満たす `R` が存在すると仮定します。これは特定の条件に対する分出の仮定です。任意の関係 `E` が自動的に満たすわけではありません。
"

/-- 限定された集合形成から普遍集合を否定する。 -/
Statement {U : Type*} (E : U → U → Prop) (hSep : ∀ A : U, ∃ R : U, TextII.BoundedRussellSpec E A R) : ¬ ∃ V : U, ∀ x : U, E x V := by
  Hint "すべての対象を元に持つものが存在すると仮定しましょう。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "`{h}` から普遍集合の候補と、どの対象もそこに属するという証明を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨V, hV⟩`"
  rcases h with ⟨V, hV⟩
  Hint (strict := true) "`{hSep}` の範囲を `{V}` に決め、限定条件を満たす対象とその条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hSep} {V} with ⟨R, hR⟩`"
  rcases hSep V with ⟨R, hR⟩
  Hint (strict := true) "第20問から、`{R}` が `{V}` の元でないことが分かります。この否定に名前を付けましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : ¬ {E} {R} {V} := TextII.boundedRussellNotMem {E} {V} {R} {hR}`"
  have hn : ¬ E R V := TextII.boundedRussellNotMem E V R hR
  Hint "`{hV}` は `{R}` にも使えます。得られる所属を `{hn}` に渡して矛盾を導きます。"
  Hint (hidden := true) "入力例　`exact {hn} ({hV} {R})`"
  exact hn (hV R)

NewTheorem TextII.noUniversalGivenBounded
DisabledTheorem TextII.noUniversalGivenBounded

Conclusion "
### 紙の証明
普遍集合 `V` が存在すると仮定します。`hSep` を `V` に適用すれば、`V` の元のうち自分に属さないものを集めた対象 `R` があります。第20問から `R ∉ V` です。一方、`V` はすべての対象を含むので `R ∈ V` です。これは矛盾です。したがって、この分出を仮定すると普遍集合は存在しません。

### 紙で考える課題
第21回第32問で単射 `i : Set α → α` を仮定したときの復号写像を `f : α → Set α` とします。対角集合 `D = {x | x ∉ f x}` を出力する行を `d` としたら、`d` の所属はどうなりますか。

今回の `V` と `R` でも、同じ形の同値を書いてください。それぞれ、どの仮定が最後の一歩を可能にしていますか。
"

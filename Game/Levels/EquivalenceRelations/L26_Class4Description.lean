import Game.Doc.Support
import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 26
Title "法4の同値類の具体的な形"

Introduction "
法 4 で r を代表元とする類を、整数 k を使って記述します。差の形と和の形を行き来するとき、倍率を変える必要はあるでしょうか。
"

/-- 法4の同値類の具体的な形。 -/
Statement (r : ℤ) : TextII.class4 r = {x : ℤ | ∃ k : ℤ, x = 4 * k + r} := by
  Hint "任意の整数 x について、外延性で二つの所属条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "両方の集合への所属条件を存在命題へ展開します。"
  Hint (hidden := true) "入力例　`simp only [TextII.class4, TextII.mem_eqClass, TextII.modRel, Set.mem_ofPred_eq]`"
  simp only [TextII.class4, TextII.mem_eqClass, TextII.modRel, Set.mem_ofPred_eq]
  Hint "同値を二方向に分けます。最初は `(∃ k, {x} - {r} = 4 * k) → ∃ k, {x} = 4 * k + {r}` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず {x} が {r} の類に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "整数 k と等式を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint "差の等式から和の等式に移るとき、4 に掛ける数は変わりますか。"
  Hint (hidden := true) "入力例　`refine ⟨{k}, ?_⟩`"
  refine ⟨k, ?_⟩
  Hint "両辺に {r} を加えると、どんな等式になりますか。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "逆向きでは {x} が右辺の形に書けると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "整数 k と等式を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint "今度は両辺から {r} を引きます。4 の倍数を表す整数はどれでしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨{k}, ?_⟩`"
  refine ⟨k, ?_⟩
  Hint "{x}-{r}=4*{k} を導きます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewDefinition TextII.class4
NewTheorem Set.mem_ofPred_eq

Conclusion "
### 紙の証明
任意の x について、x が r の類に入るとは x−r = 4k となる整数 k があることです。両辺に r を加えれば x = 4k+r です。逆は r を引けばよいので二つの集合は一致します。
"

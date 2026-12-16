import Game.Doc.Support
import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 26
Title "法4の同値類の具体的な形"

Introduction "
法 4 で r を代表元とする類を、整数 k を使って記述します。差の形と和の形を行き来するとき、証人 k はそのまま使えます。
"

/-- 法4の同値類の具体的な形。 -/
Statement (r : ℤ) : TextII.class4 r = {x : ℤ | ∃ k : ℤ, x = 4 * k + r} := by
  Hint (strict := true) "集合の外延性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の整数 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "両方の集合への所属条件を存在命題へ展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.class4, TextII.mem_eqClass, TextII.modRel, Set.mem_ofPred_eq]`"
  simp only [TextII.class4, TextII.mem_eqClass, TextII.modRel, Set.mem_ofPred_eq]
  Hint (strict := true) "同値を二方向に分けます。最初は `(∃ k, {x} - {r} = 4 * k) → ∃ k, {x} = 4 * k + {r}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "整数 k と等式を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint (strict := true) "同じ {k} を証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{k}, ?_⟩`"
  refine ⟨k, ?_⟩
  Hint (strict := true) "整数の等式を変形します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "整数 k と等式を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint (strict := true) "同じ {k} を証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{k}, ?_⟩`"
  refine ⟨k, ?_⟩
  Hint (strict := true) "{x}-{r}=4*{k} を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewDefinition TextII.class4
NewTheorem Set.mem_ofPred_eq

Conclusion "
### 紙の証明
任意の x について、x が r の類に入るとは x−r = 4k となる整数 k があることです。両辺に r を加えれば x = 4k+r です。逆は r を引けばよいので二つの集合は一致します。
"

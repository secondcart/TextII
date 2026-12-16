import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 20
Title "ω は最初の帰納的集合の選び方に依存しない"

Introduction "
帰納的な集合 I を一つ固定し、その中の帰納的な部分集合すべてに共通する元を集めて ω とします。ω 自身も帰納的で、余分な元を持たないことを確認します。

相互包含から集合の等号を示します。
"

/-- ω は最初の帰納的集合の選び方に依存しない。 -/
Statement {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I = TextII.omegaOf z s K := by
  Hint (strict := true) "相互包含から集合の等号を示します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint (strict := true) "{I} から作った ω はどの帰納的集合にも含まれます。相手の集合が帰納的であることに帰着しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.omegaSubsetAny {z} {s} {I} _ {hI}`"
  apply TextII.omegaSubsetAny z s I _ hI
  Hint (strict := true) "{K} の中の帰納的部分集合の共通部分も、初期元を含み後者で閉じています。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.omegaInductive {z} {s} {K}`"
  exact TextII.omegaInductive z s K
  -- 第2手と共通のヒント（変数名はゴールに合わせて表示）
  apply TextII.omegaSubsetAny z s K _ hK
  -- 第3手と共通のヒント（変数名はゴールに合わせて表示）
  exact TextII.omegaInductive z s I

NewTheorem TextII.omegaSubsetAny

Conclusion "
### 紙の証明
I から作った ω は任意の帰納的集合に含まれます。K から作った ω 自身が帰納的なので、一方の包含が従います。I と K の役割を交換すれば逆の包含が従い、二つの集合は等しくなります。
"

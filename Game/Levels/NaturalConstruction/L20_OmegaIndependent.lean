import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 20
Title "ω は出発点の選び方に依存しない"

Introduction "
`z` と `s` を固定し、出発点を帰納的集合 `I` から別の帰納的集合 `K` に替えます。共通部分を取る候補が変わると、できあがる ω も変わるでしょうか。
"

/-- ω は出発点の選び方に依存しない。 -/
Statement {U : Type*} (z : U) (s : U → U) (I K : Set U) (hI : TextII.IsInductiveSet z s I) (hK : TextII.IsInductiveSet z s K) : TextII.omegaOf z s I = TextII.omegaOf z s K := by
  Hint "出発点の役割を入れ替えられるように、等号を二つの包含に分けましょう。"
  Hint (hidden := true) "入力例　`apply Set.Subset.antisymm`"
  apply Set.Subset.antisymm
  Hint "`{I}` から作った ω の最小性を第19問から使い、右辺の帰納性に帰着します。"
  Hint (hidden := true) "入力例　`apply TextII.omegaSubsetAny {z} {s} {I} _ {hI}`"
  apply TextII.omegaSubsetAny z s I _ hI
  Hint "`{K}` から作った ω も帰納的だと保証するのは第15問です。"
  Hint (hidden := true) "入力例　`exact TextII.omegaInductive {z} {s} {K}`"
  exact TextII.omegaInductive z s K
  -- 第2手と共通のヒント（変数名はゴールに合わせて表示）
  apply TextII.omegaSubsetAny z s K _ hK
  -- 第3手と共通のヒント（変数名はゴールに合わせて表示）
  exact TextII.omegaInductive z s I

NewTheorem TextII.omegaIndependent
DisabledTheorem TextII.omegaIndependent

Conclusion "
### 紙の証明
`I` から作った ω は、第19問によりどの帰納的集合にも含まれます。`K` から作った ω も第15問により帰納的なので、一方の包含が従います。`I` と `K` を交換すれば逆の包含も得られ、二つの ω は一致します。

### 紙で考える課題
`U = ℤ`、`z = 0`、`s(n) = n + 1` とします。`ℤ` 全体と `{n ∈ ℤ | n ≥ −3}` がともに帰納的であることを確かめましょう。第19・20問を使って、どの帰納的集合から始めても ω が非負整数全体になる理由を両方の包含から説明してください。
"

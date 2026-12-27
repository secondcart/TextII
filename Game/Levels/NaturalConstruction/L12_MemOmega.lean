import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 12
Title "共通部分 ω への所属条件"

Introduction "
どの候補を選んでも残る元だけを集めると、何ができるでしょうか。第11問の族の共通部分 `⋂₀ TextII.inductiveSubsets z s I` を `TextII.omegaOf z s I` と定め、ω と書きます。

`Set.mem_sInter` は「共通部分に入る」を「族の全メンバーに入る」と読み替える定理です。
"

/-- 共通部分 ω への所属条件。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) : x ∈ TextII.omegaOf z s I ↔ ∀ J : Set U, J ⊆ I → TextII.IsInductiveSet z s J → x ∈ J := by
  Hint "共通部分から個々の候補へ進む向きと、逆向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "ω への所属と、一つの候補を指定する集合・包含・帰納性を受け取ります。"
  Hint (hidden := true) "入力例　`intro hx J hJI hJ`"
  intro hx J hJI hJ
  Hint "`Set.mem_sInter.mp` に、包含と帰納性を組にした証明を渡します。"
  Hint (hidden := true) "入力例　`exact Set.mem_sInter.mp {hx} {J} ⟨{hJI}, {hJ}⟩`"
  exact Set.mem_sInter.mp hx J ⟨hJI, hJ⟩
  Hint "逆向きでは、どの候補にも入るという仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "共通部分に入るために必要な全称命題に戻しましょう。"
  Hint (hidden := true) "入力例　`apply Set.mem_sInter.mpr`"
  apply Set.mem_sInter.mpr
  Hint "族の一員と、そのことの証明を受け取ります。"
  Hint (hidden := true) "入力例　`intro J hJ`"
  intro J hJ
  Hint "所属の証明を二つの条件に分けて、仮定に渡します。"
  Hint (hidden := true) "入力例　`exact {hx} {J} {hJ}.1 {hJ}.2`"
  exact hx J hJ.1 hJ.2

NewDefinition TextII.omegaOf
NewTheorem Set.mem_sInter TextII.memOmega
DisabledTheorem TextII.memOmega

Conclusion "
### 証明を振り返る
ω に入ることは、`I` の部分集合で帰納的なものすべてに入ることと同値です。この所属条件を、ω の元を取り出すときにも、元が入ることを示すときにも使います。
"

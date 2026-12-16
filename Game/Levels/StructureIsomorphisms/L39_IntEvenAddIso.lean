import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 39
Title "総仕上げ：整数と偶数全体は加法同型"

Introduction "
同じ台集合や濃度だけでなく、注目する構造を指定することが大切です。実数の二つの構成の完備順序体としての同型はここでは証明しません。
"

/-- 総仕上げ：整数と偶数全体は加法同型。 -/
Statement : TextII.AddIsoExists ℤ TextII.EvenInt := by
  Hint (strict := true) "構成済みの加法同型を証人として与えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨TextII.evenAddEquiv⟩`"
  exact ⟨TextII.evenAddEquiv⟩

NewTheorem TextII.addIsoTrans TextII.intEvenAddIso

Conclusion "
### 証明を振り返る
整数を 2 倍する全単射は加法も保ちます。整数全体と偶数全体は加法について同型ですが、乗法まで保つことはできません。
"

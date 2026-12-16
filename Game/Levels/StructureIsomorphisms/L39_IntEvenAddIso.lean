import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 39
Title "総仕上げ：整数と偶数全体は加法同型"

Introduction "同じ台集合や濃度だけでなく、注目する構造を指定することが大切です。実数の二つの構成の完備順序体としての同型はここでは証明しません。"

/-- 総仕上げ：整数と偶数全体は加法同型。 -/
Statement : TextII.AddIsoExists ℤ TextII.EvenInt := by
  Hint "構成済みの加法同型を証人として与えます。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.evenAddEquiv⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.evenAddEquiv⟩

NewTheorem TextII.addIsoTrans TextII.intEvenAddIso

Conclusion "この問題をクリアしました。第II巻の本編を終えました。次は総合演習です。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 構成済みの加法同型を証人として与えます。 Lean：`exact ⟨TextII.evenAddEquiv⟩`"

import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 14
Title "無制限な内包が破綻する理由"

Introduction "
第12問と第13問では、同じ存在命題がどんな役割を果たしましたか。この二つの結果をつないで、どの仮定を退けるべきかを確かめましょう。
"

/-- 無制限な内包が破綻する理由。 -/
Statement {U : Type*} (E : U → U → Prop) : ¬ TextII.Unrestricted E := by
  Hint "どの述語にも、それを表す対象があると仮定しましょう。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "第13問を使うと、どんな対象が存在するはずですか。得られる存在命題に名前を付けましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hex : ∃ R : {U}, TextII.RussellSpec {E} R := TextII.unrestrictedGivesRussell {E} {h}`"
  have hex : ∃ R : U, TextII.RussellSpec E R := TextII.unrestrictedGivesRussell E h
  Hint "第12問で否定した存在命題が `{hex}` です。その否定に `{hex}` を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.noRussellObject {E} {hex}`"
  exact TextII.noRussellObject E hex

NewTheorem TextII.unrestrictedImpossible
DisabledTheorem TextII.unrestrictedImpossible

Conclusion "
### 紙の証明
どんな条件でも、それを満たす対象をすべて集められると仮定します。すると「自分自身に属さない」という条件を満たすものを集めた対象が存在します。これは第12問に反します。したがって無制限な内包は成り立ちません。
"

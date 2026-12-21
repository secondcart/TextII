import Game.Levels.CompositionQuotients.L01_CompValue
import Game.Levels.CompositionQuotients.L02_CompInjective
import Game.Levels.CompositionQuotients.L03_CompSurjective
import Game.Levels.CompositionQuotients.L04_CompBijective
import Game.Levels.CompositionQuotients.L05_InjectiveOfComp
import Game.Levels.CompositionQuotients.L06_SurjectiveOfComp
import Game.Levels.CompositionQuotients.L07_CompBijectiveParts
import Game.Levels.CompositionQuotients.L08_MiddleComp
import Game.Levels.CompositionQuotients.L09_OneNotSurj
import Game.Levels.CompositionQuotients.L10_TwoNotInj
import Game.Levels.CompositionQuotients.L11_ProjectionValue
import Game.Levels.CompositionQuotients.L12_ProjectionSurj
import Game.Levels.CompositionQuotients.L13_LiftRule
import Game.Levels.CompositionQuotients.L14_DescendRep
import Game.Levels.CompositionQuotients.L15_FactorExist
import Game.Levels.CompositionQuotients.L16_FactorUniqueness
import Game.Levels.CompositionQuotients.L17_FactorUnique
import Game.Levels.CompositionQuotients.L18_DescendSurj
import Game.Levels.CompositionQuotients.L19_ModProjection
import Game.Levels.CompositionQuotients.L20_Mod4To2Rel
import Game.Levels.CompositionQuotients.L21_Mod4To2Respect
import Game.Levels.CompositionQuotients.L22_Mod4To2Value
import Game.Levels.CompositionQuotients.L23_Mod4To2Surj
import Game.Levels.CompositionQuotients.L24_Q4ZeroEqFour
import Game.Levels.CompositionQuotients.L25_Q3ZeroNeFour
import Game.Levels.CompositionQuotients.L26_NoMod4To3
import Game.Levels.CompositionQuotients.L27_ProjectionInjectiveIff
import Game.Levels.CompositionQuotients.L28_FiberRelation
import Game.Levels.CompositionQuotients.L29_ToRangeValue
import Game.Levels.CompositionQuotients.L30_ToRangeRespect
import Game.Levels.CompositionQuotients.L31_QuotientRangeValue
import Game.Levels.CompositionQuotients.L32_QuotientRangeInj
import Game.Levels.CompositionQuotients.L33_QuotientRangeSurj
import Game.Levels.CompositionQuotients.L34_QuotientRangeBij

World "CompositionQuotients"
Title "第16回　写像の合成と商集合"
Introduction "
法 4 の合同類を、代表元をそのまま使って法 2 の合同類に送れるでしょうか。行き先を法 3 に替えると、何が変わるでしょうか。

まず二つの写像を続けたとき、出発点と終点だけを見て中間の写像について何が分かるかを調べます。次に、同値な入力を一つの類にまとめても、元の写像を再現できる条件を探します。最後に、どんな写像からも商集合と像の間の全単射が得られることを示します。

証人や反例は入力例を開く前に考えてみてください。別の正しい選び方をした場合、その先のヒントが表示されないことがあります。
"
Conclusion "
### 合成から分かること
`g ∘ f` が単射なら f は単射、全射なら g は全射です。一方、合成が全単射でも f が使わない中間の元があると、f の全射性や g の単射性は保証されません。第8〜10問では `Unit` から `Bool` を経て `Unit` に戻る例で確かめました。

### 商を通る写像
同値な a と b に対して `f a = f b` なら、a の類を `f a` に送る写像 F が定まります。これが `f = F ∘ TextII.projection s` の意味です。すべての類が射影で得られるので、F の値はどこでも決まり、候補は一つです。

### 代表元を替えてもよいか
法 4 で合同な二つの整数は法 2 でも合同です。したがって代表元をそのまま使って法 2 の類に送れます。法 3 では 0 と 4 が別々の類に入るため、同じ指定では一つの入力に二つの出力が必要になってしまいます。

### 商集合と像の全単射
`f a = f b` で入力をまとめると、同じ値を与える入力はすでに同じ類です。像のどの元にも、その値を与える入力があります。この二つの事実から、a の類を `f a` に送る写像が商集合と像の間の全単射になります。

### 代表元と選択公理
第14回では全射から右逆写像を作るため、すべての出力に対して入力を一つずつ選びました。今回は `Quotient.inductionOn` で任意の代表元について証明し、`Quotient.lift` で値が代表元によらないことを使いました。各類の代表元を一斉に選ぶ必要はありません。商を通る写像の一意存在と、商集合と像の全単射の証明には、排中律も選択公理も使いません。

一方、整数の合同類の例では、第11回の `TextII.modSetoid` を使います。その証明まで Lean でたどると `Classical.choice` への依存があります。これは、今回の写像を作るために代表元の選択が必要だという意味ではありません。

次に学べるのは第17回「有限集合と無限集合」です。
"

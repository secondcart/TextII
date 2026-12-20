import Game.Levels.OrderRelations.L01_SubsetPartial
import Game.Levels.OrderRelations.L02_DvdRefl
import Game.Levels.OrderRelations.L03_DvdAnti
import Game.Levels.OrderRelations.L04_DvdTrans
import Game.Levels.OrderRelations.L05_DvdPartial
import Game.Levels.OrderRelations.L06_RealTotal
import Game.Levels.OrderRelations.L07_GreatestUnique
import Game.Levels.OrderRelations.L08_LeastUnique
import Game.Levels.OrderRelations.L09_GreatestMaximal
import Game.Levels.OrderRelations.L10_LeastMinimal
import Game.Levels.OrderRelations.L11_MaximalGreatest
import Game.Levels.OrderRelations.L12_OmitProper
import Game.Levels.OrderRelations.L13_OmitMaximal
import Game.Levels.OrderRelations.L14_Omit3
import Game.Levels.OrderRelations.L15_Omit2
import Game.Levels.OrderRelations.L16_Omit1
import Game.Levels.OrderRelations.L17_NoUpperOmissions
import Game.Levels.OrderRelations.L18_NoGreatestProper
import Game.Levels.OrderRelations.L19_UpperUnique
import Game.Levels.OrderRelations.L20_InfUnique
import Game.Levels.OrderRelations.L21_GreatestSup
import Game.Levels.OrderRelations.L22_SupMemGreatest
import Game.Levels.OrderRelations.L23_LeastInf
import Game.Levels.OrderRelations.L24_InfMemLeast
import Game.Levels.OrderRelations.L25_SingletonBounds
import Game.Levels.OrderRelations.L26_SingletonSup
import Game.Levels.OrderRelations.L27_SingletonLower
import Game.Levels.OrderRelations.L28_SingletonInf
import Game.Levels.OrderRelations.L29_MidpointWitness
import Game.Levels.OrderRelations.L30_OpenSup
import Game.Levels.OrderRelations.L31_ReflectInterval
import Game.Levels.OrderRelations.L32_OpenInf
import Game.Levels.OrderRelations.L33_PowersetGreatest
import Game.Levels.OrderRelations.L34_PowersetLeast
import Game.Levels.OrderRelations.L35_SingletonSubset
import Game.Levels.OrderRelations.L36_PowersetNotTotal
import Game.Levels.OrderRelations.L37_Lcm12
import Game.Levels.OrderRelations.L38_Upper46
import Game.Levels.OrderRelations.L39_Sup46
import Game.Levels.OrderRelations.L40_P12NotMem
import Game.Levels.OrderRelations.L41_NoGreatest46

World "OrderRelations"
Title "第12回　順序関係"
Introduction "
整数 4 と 6 を比べると、通常の大小では 6 の方が大きく、整除ではどちらも相手を割り切れません。何を「以下」と読むかで、最大元や上限はどう変わるでしょうか。

この回では `R a b` を「a は b 以下」と読みます。集合の包含、正の自然数の整除、実数の通常の順序を例に、半順序と全順序を比べます。比較する集合 B と、上界の候補を選ぶ台集合を区別しながら進めましょう。
"
Conclusion "
### 最大元・極大元・上限

最大元と極大元はどちらも B の元です。最大元は B のすべての元以上です。極大元には、B の中で自分より真に大きい元がありません。ほかの元と比較できないこともあります。第11問のように全順序ならすべての元と比較できるので、極大元は最大元になります。

上限は上界の中で最小のものです。上限が B に属すれば最大元になり、逆に最大元は必ず上限になります。

### 上界をどこから選ぶか

- **包含**　`{1, 2, 3}` の真部分集合のうち、二元集合はどれも極大で、最大元はありません。上界も真部分集合に限ると存在しません。冪集合全体から上界を選べば、`{1, 2, 3}` が上限です。
- **実数の順序**　開区間 `(0, 1)` は上限が 1、下限が 0 です。どちらの端点も区間に入らず、最大元も最小元もありません。全順序なので極大元も極小元もありません。
- **整除**　正の自然数の中で `{4, 6}` の上限は 12 です。12 は集合に入らず、最大元はありません。4 と 6 は互いに割り切れず、どちらも極大元です。

### 排中律を使ったところ

第11・13・17問では `by_cases` で二元が等しいかどうかを分けました。第30・32問では `by_contra` による背理法で上界や下界の不等式を示しました。第11問で最初に比較の向きを分けたときは、全順序の仮定が与える選言を使っています。

第14回も終えたら第15回「像と逆像」へ、第19回も終えたら第27回「構造として数学を見る」へ進めます。
"

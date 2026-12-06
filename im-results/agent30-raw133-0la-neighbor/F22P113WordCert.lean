import F22P113WordSafety
namespace BB6.Agent10F22P113WordSafety
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def certNfa (n : Nat) : Row := if n < 1841 then (if n < 920 then (if n < 460 then (if n < 230 then (if n < 115 then (if n < 57 then (if n < 28 then (if n < 14 then (if n < 7 then (if n < 3 then (if n < 1 then ⟨[],[541],false⟩ else (if n < 2 then ⟨[],[578],false⟩ else ⟨[],[],false⟩)) else (if n < 5 then (if n < 4 then ⟨[],[579],false⟩ else ⟨[],[1229],false⟩) else (if n < 6 then ⟨[],[],false⟩ else ⟨[],[1230],false⟩))) else (if n < 10 then (if n < 8 then ⟨[10],[1305],false⟩ else (if n < 9 then ⟨[],[],false⟩ else ⟨[],[560],false⟩)) else (if n < 12 then (if n < 11 then ⟨[],[1376],false⟩ else ⟨[],[],false⟩) else (if n < 13 then ⟨[100,115,669,784,792,826,912,1038,1045,1055,1121,1128,1165,1172,1179,1207,1261,1301,1312,1327,1346,1372,1391,1425,1442,1473,1512,1606,1730,1768,1805],[10,55,115,136,235,268,540,651,652,659,752,838,851,872,908,1005,1034,1041,1058,1113,1161,1210,1218,1264,1283,1291,1323,1335,1336,1342,1364,1368,1394,1421,1429,1445,1483,1490,1513,1515,1520,1541,1550,1584,1609,1644,1645,1692,1706,1720,1754,1764,1772,1823],true⟩ else ⟨[154,1449],[1453],false⟩)))) else (if n < 21 then (if n < 17 then (if n < 15 then ⟨[],[],false⟩ else (if n < 16 then ⟨[100,583,607,615,623,629,633,853,860,888,1028,1084,1219,1285,1365,1377,1406,1610,1679,1838],[10,28,540,582,590,597,598,606,614,622,632,851,852,858,859,873,887,938,939,945,946,954,1011,1012,1027,1062,1063,1087,1182,1183,1189,1190,1196,1197,1218,1284,1376,1395,1484,1491,1542,1585,1666,1830,1837],true⟩ else ⟨[154,1526],[1530],false⟩)) else (if n < 19 then (if n < 18 then ⟨[],[],false⟩ else ⟨[],[13,22,49,94,109,160,181,409,631,636,672,787,795,829,915,982,1057,1086,1091,1131,1263,1304,1315,1330,1332,1349,1365,1375,1404,1409,1444,1514,1608,1613,1771],false⟩) else (if n < 20 then ⟨[100,1606],[1609],false⟩ else ⟨[],[],false⟩))) else (if n < 24 then (if n < 22 then ⟨[660,719,726,733,748,755,762,839,1008,1057,1059,1074,1096,1144,1219,1339,1365,1432,1437,1439,1516,1521,1601,1603,1610,1707,1723,1755,1783],[652,723,730,873,909,1035,1042,1113,1118,1162,1211,1218,1284,1309,1324,1336,1343,1364,1369,1395,1417,1422,1436,1484,1491,1542,1645,1673,1727,1754,1765,1773,1802],true⟩ else (if n < 23 then ⟨[1684],[1687],false⟩ else ⟨[],[],false⟩)) else (if n < 26 then (if n < 25 then ⟨[],[1306,1762],false⟩ else ⟨[28,1758],[1761],false⟩) else (if n < 27 then ⟨[],[],false⟩ else ⟨[],[575],false⟩))))) else (if n < 42 then (if n < 35 then (if n < 31 then (if n < 29 then ⟨[],[1837],false⟩ else (if n < 30 then ⟨[],[],false⟩ else ⟨[],[13,22,49,636,1091,1409,1613],false⟩)) else (if n < 33 then (if n < 32 then ⟨[55,658],[661],false⟩ else ⟨[],[],false⟩) else (if n < 34 then ⟨[100,629,719,726,733,748,755,762,774,925,1096,1144,1219,1270,1285,1365,1377,1402,1406,1439,1485,1516,1603,1610,1616,1631,1679,1795],[10,28,55,540,582,590,597,598,606,614,622,632,723,730,851,852,858,859,872,873,887,909,938,939,945,953,954,1011,1027,1035,1042,1062,1113,1118,1162,1182,1183,1189,1196,1211,1218,1283,1284,1324,1336,1364,1369,1376,1395,1405,1417,1422,1436,1483,1484,1491,1542,1584,1585,1665,1666,1673,1678,1727,1754,1765,1802,1829,1830,1837],true⟩ else ⟨[154,736],[740],false⟩))) else (if n < 38 then (if n < 36 then ⟨[],[],false⟩ else (if n < 37 then ⟨[100,583,607,615,623,633,853,888,1028,1084,1088,1184,1191,1219,1285,1365,1377,1406,1679,1760,1838],[28,582,590,597,598,606,614,622,852,859,873,887,939,945,946,954,1011,1012,1027,1062,1063,1087,1182,1183,1189,1190,1196,1197,1218,1284,1376,1484,1585,1666,1830,1837],true⟩ else ⟨[154,814],[818],false⟩)) else (if n < 40 then (if n < 39 then ⟨[],[],false⟩ else ⟨[58,205,662,1452,1466],[652,716,723,730,745,752,1005,1093,1113,1211,1218,1284,1336,1364,1429,1513,1600,1645,1692,1720,1754,1773,1780],true⟩) else (if n < 41 then ⟨[894],[897],false⟩ else ⟨[],[],false⟩)))) else (if n < 49 then (if n < 45 then (if n < 43 then ⟨[],[13,34,49,160,409,1226,1384,1454,1596],false⟩ else (if n < 44 then ⟨[100,975],[978],false⟩ else ⟨[],[],false⟩)) else (if n < 47 then (if n < 46 then ⟨[],[40],false⟩ else ⟨[115,1055],[1058],false⟩) else (if n < 48 then ⟨[],[],false⟩ else ⟨[100,979,1402,1606],[10,28,55,540,597,773,851,858,872,873,924,938,953,1182,1218,1269,1283,1284,1364,1376,1394,1405,1483,1484,1490,1541,1584,1609,1615,1630,1665,1678,1794,1829],true⟩))) else (if n < 53 then (if n < 51 then (if n < 50 then ⟨[154,1132],[1136],false⟩ else ⟨[],[],false⟩) else (if n < 52 then ⟨[],[13,58,540,662,739,817,841,1059,1135,1439,1452,1466,1523,1529,1603,1709],false⟩ else ⟨[55,1210],[1213],false⟩)) else (if n < 55 then (if n < 54 then ⟨[],[],false⟩ else ⟨[],[551],false⟩) else (if n < 56 then ⟨[],[1218],false⟩ else ⟨[],[],false⟩)))))) else (if n < 86 then (if n < 71 then (if n < 64 then (if n < 60 then (if n < 58 then ⟨[655,726,733,876,1214,1287,1339,1398,1439,1487,1494,1545,1648,1776],[716,723,730,745,752,759,823,976,1005,1056,1071,1093,1113,1141,1262,1298,1309,1331,1336,1364,1417,1429,1436,1443,1513,1600,1607,1720,1727,1754,1780,1802],false⟩ else (if n < 59 then ⟨[1222],[1225],false⟩ else ⟨[],[],false⟩)) else (if n < 62 then (if n < 61 then ⟨[719,748,755,1008,1096,1214,1287,1339,1432,1603,1723,1783],[716,723,730,745,752,759,976,1005,1056,1071,1093,1113,1118,1141,1309,1331,1336,1364,1417,1429,1436,1513,1600,1607,1720,1727,1754,1780,1802],false⟩ else ⟨[1233],[1236],false⟩) else (if n < 63 then ⟨[],[],false⟩ else ⟨[719,726,733,748,755,762,1059,1096,1144,1432,1439,1516,1603],[909,1035,1042,1118,1162,1324,1343,1369,1417,1422,1673,1727,1765,1802],false⟩))) else (if n < 67 then (if n < 65 then ⟨[1240],[1243],false⟩ else (if n < 66 then ⟨[],[],false⟩ else ⟨[719,726,733,748,755,762,965,1059,1096,1144,1432,1439,1516,1603,1695],[666,781,789,796,909,1035,1042,1118,1125,1162,1169,1176,1204,1324,1343,1369,1417,1422,1470,1673,1727,1765,1802],false⟩)) else (if n < 69 then (if n < 68 then ⟨[1247],[1250],false⟩ else ⟨[],[],false⟩) else (if n < 70 then ⟨[58,220,325,400,776,876,927,1272,1287,1452,1461,1466,1487,1618,1633,1681,1797],[716,723,730,745,752,759,976,1093,1113,1141,1331,1364,1388,1417,1436,1513,1600,1607,1754],false⟩ else ⟨[1254],[1257],false⟩)))) else (if n < 78 then (if n < 74 then (if n < 72 then ⟨[],[],false⟩ else (if n < 73 then ⟨[],[49,160,409],false⟩ else ⟨[100,1261],[1264],false⟩)) else (if n < 76 then (if n < 75 then ⟨[],[],false⟩ else ⟨[],[13,58,1135,1452,1466],false⟩) else (if n < 77 then ⟨[10,1268],[1271],false⟩ else ⟨[],[],false⟩))) else (if n < 82 then (if n < 80 then (if n < 79 then ⟨[58,662,739,1135,1452,1466,1523],[716,723,730,745,752,759,1005,1056,1093,1113,1141,1211,1218,1284,1336,1364,1429,1436,1513,1600,1645,1692,1720,1754,1773,1780],true⟩ else ⟨[1276],[1279],false⟩) else (if n < 81 then ⟨[],[],false⟩ else ⟨[],[70],false⟩)) else (if n < 84 then (if n < 83 then ⟨[55,1283],[1286],false⟩ else ⟨[],[],false⟩) else (if n < 85 then ⟨[],[13],false⟩ else ⟨[55,1290],[1293],false⟩))))) else (if n < 100 then (if n < 93 then (if n < 89 then (if n < 87 then ⟨[],[],false⟩ else (if n < 88 then ⟨[],[61,64,244,741,1137,1454,1531],false⟩ else ⟨[136,1297],[1300],false⟩)) else (if n < 91 then (if n < 90 then ⟨[],[],false⟩ else ⟨[],[61,64,172,259,741,1137,1454,1480],false⟩) else (if n < 92 then ⟨[136,1308],[1311],false⟩ else ⟨[],[],false⟩))) else (if n < 96 then (if n < 94 then ⟨[660,1219,1446,1551,1610],[852,873,1218,1284,1376,1395,1484,1491,1542,1585],true⟩ else (if n < 95 then ⟨[1316],[1319],false⟩ else ⟨[],[],false⟩)) else (if n < 98 then (if n < 97 then ⟨[],[67,289,292,343,769,1237,1567,1737],false⟩ else ⟨[235,1323],[1326],false⟩) else (if n < 99 then ⟨[],[],false⟩ else ⟨[],[554],false⟩)))) else (if n < 107 then (if n < 103 then (if n < 101 then ⟨[],[1331],false⟩ else (if n < 102 then ⟨[],[],false⟩ else ⟨[],[79],false⟩)) else (if n < 105 then (if n < 104 then ⟨[115,1335],[1338],false⟩ else ⟨[],[],false⟩) else (if n < 106 then ⟨[],[61,172,193,214,226,229,259,370,388,433,487,834,1237,1244,1454,1702],false⟩ else ⟨[136,1342],[1345],false⟩))) else (if n < 111 then (if n < 109 then (if n < 108 then ⟨[],[],false⟩ else ⟨[1219,1265,1446,1551,1824],[852,873,1218,1284,1376,1484,1585],false⟩) else (if n < 110 then ⟨[1350],[1353],false⟩ else ⟨[],[],false⟩)) else (if n < 113 then (if n < 112 then ⟨[1294],[716,723,730,745,752,759,962,1005,1071,1093,1113,1141,1336,1364,1429,1436,1513,1600,1692,1720,1754,1780],false⟩ else ⟨[1357],[1360],false⟩) else (if n < 114 then ⟨[],[],false⟩ else ⟨[],[557],false⟩))))))) else (if n < 172 then (if n < 143 then (if n < 129 then (if n < 122 then (if n < 118 then (if n < 116 then ⟨[],[1364],false⟩ else (if n < 117 then ⟨[],[],false⟩ else ⟨[],[67,289,334,340,343,346,349,415,421,478,514,920,1237,1251,1790,1819],false⟩)) else (if n < 120 then (if n < 119 then ⟨[235,1368],[1371],false⟩ else ⟨[],[],false⟩) else (if n < 121 then ⟨[876,1287,1487],[976,1331],false⟩ else ⟨[1380],[1383],false⟩))) else (if n < 125 then (if n < 123 then ⟨[],[],false⟩ else (if n < 124 then ⟨[],[13],false⟩ else ⟨[136,1387],[1390],false⟩)) else (if n < 127 then (if n < 126 then ⟨[],[],false⟩ else ⟨[],[58,205,540,662,1452,1466,1553],false⟩) else (if n < 128 then ⟨[55,1394],[1397],false⟩ else ⟨[],[],false⟩)))) else (if n < 136 then (if n < 132 then (if n < 130 then ⟨[],[13,16,34,49,160,409,648,779,848,930,1217,1226,1275,1401,1464,1497,1548,1591,1621,1636,1641,1800],false⟩ else (if n < 131 then ⟨[100,1402],[1405],false⟩ else ⟨[],[],false⟩)) else (if n < 134 then (if n < 133 then ⟨[121,205,662,1553],[716,723,730,745,752,759,962,1005,1056,1093,1113,1141,1211,1218,1284,1336,1364,1429,1436,1513,1600,1692,1720,1754,1780],true⟩ else ⟨[1410],[1413],false⟩) else (if n < 135 then ⟨[],[],false⟩ else ⟨[],[563],false⟩))) else (if n < 139 then (if n < 137 then ⟨[],[1417],false⟩ else (if n < 138 then ⟨[],[],false⟩ else ⟨[],[61],false⟩)) else (if n < 141 then (if n < 140 then ⟨[235,1421],[1424],false⟩ else ⟨[],[],false⟩) else (if n < 142 then ⟨[],[112],false⟩ else ⟨[268,1428],[1431],false⟩))))) else (if n < 157 then (if n < 150 then (if n < 146 then (if n < 144 then ⟨[],[],false⟩ else (if n < 145 then ⟨[],[112],false⟩ else ⟨[268,1435],[1438],false⟩)) else (if n < 148 then (if n < 147 then ⟨[],[],false⟩ else ⟨[],[34,49,160,409,1217],false⟩) else (if n < 149 then ⟨[100,1442],[1445],false⟩ else ⟨[],[],false⟩))) else (if n < 153 then (if n < 151 then ⟨[],[58,1452,1466],false⟩ else (if n < 152 then ⟨[10,1457],[1460],false⟩ else ⟨[],[],false⟩)) else (if n < 155 then (if n < 154 then ⟨[],[566],false⟩ else ⟨[],[1465],false⟩) else (if n < 156 then ⟨[],[],false⟩ else ⟨[],[67],false⟩)))) else (if n < 164 then (if n < 160 then (if n < 158 then ⟨[382,1469],[1472],false⟩ else (if n < 159 then ⟨[],[],false⟩ else ⟨[979],[1376,1458],false⟩)) else (if n < 162 then (if n < 161 then ⟨[1476],[1479],false⟩ else ⟨[],[],false⟩) else (if n < 163 then ⟨[],[70],false⟩ else ⟨[55,1483],[1486],false⟩))) else (if n < 168 then (if n < 166 then (if n < 165 then ⟨[],[],false⟩ else ⟨[],[121,205,1553,1826],false⟩) else (if n < 167 then ⟨[55,1490],[1493],false⟩ else ⟨[],[],false⟩)) else (if n < 170 then (if n < 169 then ⟨[13,58,662,739,1135,1452,1466,1523,1529,1709],[716,723,730,745,752,759,1005,1056,1093,1113,1141,1211,1218,1284,1336,1364,1429,1436,1513,1600,1720,1754,1780],true⟩ else ⟨[1498],[1501],false⟩) else (if n < 171 then ⟨[],[],false⟩ else ⟨[726,733,755,1008,1339,1432,1516,1695,1723],[666,781,789,796,909,1035,1042,1118,1125,1162,1169,1176,1204,1309,1324,1369,1417,1422,1470,1673,1727,1765,1802],false⟩)))))) else (if n < 201 then (if n < 186 then (if n < 179 then (if n < 175 then (if n < 173 then ⟨[1505],[1508],false⟩ else (if n < 174 then ⟨[],[],false⟩ else ⟨[],[133],false⟩)) else (if n < 177 then (if n < 176 then ⟨[115,1512],[1515],false⟩ else ⟨[],[],false⟩) else (if n < 178 then ⟨[],[13],false⟩ else ⟨[55,1519],[1522],false⟩))) else (if n < 182 then (if n < 180 then ⟨[],[],false⟩ else (if n < 181 then ⟨[1219,1265,1824],[873,1218,1284,1484],false⟩ else ⟨[1534],[1537],false⟩)) else (if n < 184 then (if n < 183 then ⟨[],[],false⟩ else ⟨[],[121,1826],false⟩) else (if n < 185 then ⟨[55,1541],[1544],false⟩ else ⟨[],[],false⟩)))) else (if n < 193 then (if n < 189 then (if n < 187 then ⟨[],[13],false⟩ else (if n < 188 then ⟨[55,1549],[1552],false⟩ else ⟨[],[],false⟩)) else (if n < 191 then (if n < 190 then ⟨[719,726,733,748,755,762,965,1008,1074,1096,1144,1339,1432,1439,1516,1603,1695,1723,1783],[666,781,789,796,909,1035,1042,1118,1125,1162,1169,1176,1204,1309,1324,1369,1417,1422,1470,1673,1727,1765,1802],false⟩ else ⟨[1556],[1559],false⟩) else (if n < 192 then ⟨[],[],false⟩ else ⟨[655,726,733,1214,1339,1432,1516,1648,1695,1776],[666,716,723,730,745,752,759,781,789,796,823,909,1035,1042,1056,1093,1113,1118,1125,1141,1162,1169,1176,1204,1298,1309,1324,1331,1364,1369,1417,1422,1470,1513,1600,1607,1673,1727,1754,1765,1802],false⟩))) else (if n < 197 then (if n < 195 then (if n < 194 then ⟨[1563],[1566],false⟩ else ⟨[],[],false⟩) else (if n < 196 then ⟨[655,755,1008,1339,1432,1516,1648,1695,1723],[666,781,789,796,823,909,1035,1042,1125,1162,1169,1176,1204,1298,1309,1324,1369,1417,1422,1470,1673,1727,1765,1802],false⟩ else ⟨[1570],[1573],false⟩)) else (if n < 199 then (if n < 198 then ⟨[],[],false⟩ else ⟨[121,1553,1826],[716,723,730,745,752,759,962,1056,1093,1113,1141,1364,1429,1436,1513,1600,1692,1754],false⟩) else (if n < 200 then ⟨[1577],[1580],false⟩ else ⟨[],[],false⟩))))) else (if n < 215 then (if n < 208 then (if n < 204 then (if n < 202 then ⟨[],[58,220,927,1272,1287,1452,1466,1487,1618,1681,1797],false⟩ else (if n < 203 then ⟨[10,1584],[1587],false⟩ else ⟨[],[],false⟩)) else (if n < 206 then (if n < 205 then ⟨[855,876,1287,1487,1588],[976,1331,1403,1607],true⟩ else ⟨[1592],[1595],false⟩) else (if n < 207 then ⟨[],[],false⟩ else ⟨[],[112],false⟩))) else (if n < 211 then (if n < 209 then ⟨[268,1599],[1602],false⟩ else (if n < 210 then ⟨[],[],false⟩ else ⟨[],[58,1452,1466],false⟩)) else (if n < 213 then (if n < 212 then ⟨[10,1614],[1617],false⟩ else ⟨[],[],false⟩) else (if n < 214 then ⟨[1339],[1309,1417],false⟩ else ⟨[1622],[1625],false⟩)))) else (if n < 222 then (if n < 218 then (if n < 216 then ⟨[],[],false⟩ else (if n < 217 then ⟨[],[58,1452,1466],false⟩ else ⟨[10,1629],[1632],false⟩)) else (if n < 220 then (if n < 219 then ⟨[],[],false⟩ else ⟨[855,862,876,942,957,1287,1487,1588,1669,1833],[976,1331,1403,1607],true⟩) else (if n < 221 then ⟨[1637],[1640],false⟩ else ⟨[],[],false⟩))) else (if n < 226 then (if n < 224 then (if n < 223 then ⟨[],[169],false⟩ else ⟨[115,1644],[1647],false⟩) else (if n < 225 then ⟨[],[],false⟩ else ⟨[1339,1648],[1298,1309,1417],false⟩)) else (if n < 228 then (if n < 227 then ⟨[1651],[1654],false⟩ else ⟨[],[],false⟩) else (if n < 229 then ⟨[1339,1648],[1298,1309,1417],false⟩ else ⟨[1658],[1661],false⟩)))))))) else (if n < 345 then (if n < 287 then (if n < 258 then (if n < 244 then (if n < 237 then (if n < 233 then (if n < 231 then ⟨[],[],false⟩ else (if n < 232 then ⟨[],[220,325,1272,1633,1681],false⟩ else ⟨[10,1665],[1668],false⟩)) else (if n < 235 then (if n < 234 then ⟨[],[],false⟩ else ⟨[],[569],false⟩) else (if n < 236 then ⟨[],[1673],false⟩ else ⟨[],[],false⟩))) else (if n < 240 then (if n < 238 then ⟨[],[196],false⟩ else (if n < 239 then ⟨[115,1677],[1680],false⟩ else ⟨[],[],false⟩)) else (if n < 242 then (if n < 241 then ⟨[],[199],false⟩ else ⟨[115,1691],[1694],false⟩) else (if n < 243 then ⟨[],[],false⟩ else ⟨[1059,1516],[909,1035,1042,1162,1324,1343,1369,1417,1422,1673,1765],false⟩)))) else (if n < 251 then (if n < 247 then (if n < 245 then ⟨[1698],[1701],false⟩ else (if n < 246 then ⟨[],[],false⟩ else ⟨[],[13],false⟩)) else (if n < 249 then (if n < 248 then ⟨[55,1705],[1708],false⟩ else ⟨[],[],false⟩) else (if n < 250 then ⟨[220,322,496,517,585,593,609,617,625,855,862,890,942,1030,1287,1681],[976,1331,1388,1403,1417,1607],false⟩ else ⟨[1712],[1715],false⟩))) else (if n < 254 then (if n < 252 then ⟨[],[],false⟩ else (if n < 253 then ⟨[],[112],false⟩ else ⟨[268,1719],[1722],false⟩)) else (if n < 256 then (if n < 255 then ⟨[],[],false⟩ else ⟨[],[190],false⟩) else (if n < 257 then ⟨[136,1726],[1729],false⟩ else ⟨[],[],false⟩))))) else (if n < 272 then (if n < 265 then (if n < 261 then (if n < 259 then ⟨[1214,1339,1648,1776],[716,723,730,745,752,759,1005,1056,1071,1093,1113,1141,1298,1309,1331,1336,1364,1417,1429,1436,1513,1600,1607,1720,1727,1754,1780],false⟩ else (if n < 260 then ⟨[1733],[1736],false⟩ else ⟨[],[],false⟩)) else (if n < 263 then (if n < 262 then ⟨[13,58,739,817,841,1135,1452,1466,1523,1529,1709],[716,723,730,745,752,759,1056,1093,1113,1141,1364,1429,1436,1513,1600,1754],false⟩ else ⟨[1740],[1743],false⟩) else (if n < 264 then ⟨[],[],false⟩ else ⟨[1294],[716,723,730,745,752,759,1071,1093,1113,1141,1429,1600,1754,1780],false⟩))) else (if n < 268 then (if n < 266 then ⟨[1747],[1750],false⟩ else (if n < 267 then ⟨[],[],false⟩ else ⟨[],[572],false⟩)) else (if n < 270 then (if n < 269 then ⟨[],[1754],false⟩ else ⟨[],[],false⟩) else (if n < 271 then ⟨[],[67,280,292,811,1237,1567,1737],false⟩ else ⟨[235,1764],[1767],false⟩)))) else (if n < 279 then (if n < 275 then (if n < 273 then ⟨[],[],false⟩ else (if n < 274 then ⟨[],[112],false⟩ else ⟨[268,1772],[1775],false⟩)) else (if n < 277 then (if n < 276 then ⟨[],[],false⟩ else ⟨[],[112],false⟩) else (if n < 278 then ⟨[268,1779],[1782],false⟩ else ⟨[],[],false⟩))) else (if n < 283 then (if n < 281 then (if n < 280 then ⟨[1516,1695],[666,781,789,796,909,1035,1042,1125,1162,1169,1176,1204,1324,1369,1422,1470,1673,1765],false⟩ else ⟨[1786],[1789],false⟩) else (if n < 282 then ⟨[],[],false⟩ else ⟨[],[58,1452,1466],false⟩)) else (if n < 285 then (if n < 284 then ⟨[10,1793],[1796],false⟩ else ⟨[],[],false⟩) else (if n < 286 then ⟨[],[190],false⟩ else ⟨[136,1801],[1804],false⟩)))))) else (if n < 316 then (if n < 301 then (if n < 294 then (if n < 290 then (if n < 288 then ⟨[],[],false⟩ else (if n < 289 then ⟨[719,726,733,748,755,762,965,1059,1096,1144,1432,1439,1516,1603,1695],[666,781,789,796,909,1035,1042,1118,1125,1162,1169,1176,1204,1324,1343,1369,1417,1422,1470,1673,1727,1765,1802],false⟩ else ⟨[1808],[1811],false⟩)) else (if n < 292 then (if n < 291 then ⟨[],[],false⟩ else ⟨[1516,1695],[666,781,789,796,909,1035,1042,1125,1162,1169,1176,1204,1324,1369,1422,1470,1673,1765],false⟩) else (if n < 293 then ⟨[1815],[1818],false⟩ else ⟨[],[],false⟩))) else (if n < 297 then (if n < 295 then ⟨[],[13],false⟩ else (if n < 296 then ⟨[55,1822],[1825],false⟩ else ⟨[],[],false⟩)) else (if n < 299 then (if n < 298 then ⟨[],[325,400,776,1633],false⟩ else ⟨[10,1829],[1832],false⟩) else (if n < 300 then ⟨[],[],false⟩ else ⟨[],[58,220,322,855,1186,1287,1452,1466,1681],false⟩)))) else (if n < 308 then (if n < 304 then (if n < 302 then ⟨[28,581],[584],false⟩ else (if n < 303 then ⟨[],[],false⟩ else ⟨[],[220,322,855,1186,1287,1681],false⟩)) else (if n < 306 then (if n < 305 then ⟨[28,589],[592],false⟩ else ⟨[],[],false⟩) else (if n < 307 then ⟨[],[220,322,585,609,625,855,862,1030,1186,1193,1287,1681],false⟩ else ⟨[28,597],[600],false⟩))) else (if n < 312 then (if n < 310 then (if n < 309 then ⟨[],[],false⟩ else ⟨[],[220,322,855,1186,1287,1681],false⟩) else (if n < 311 then ⟨[28,605],[608],false⟩ else ⟨[],[],false⟩)) else (if n < 314 then (if n < 313 then ⟨[],[220,322,855,1186,1287,1681],false⟩ else ⟨[28,613],[616],false⟩) else (if n < 315 then ⟨[],[],false⟩ else ⟨[],[220,322,855,1186,1287,1681],false⟩))))) else (if n < 330 then (if n < 323 then (if n < 319 then (if n < 317 then ⟨[28,621],[624],false⟩ else (if n < 318 then ⟨[],[],false⟩ else ⟨[],[16,34,37,49,588,596,604,612,620,628,641,893,960,1033,1103,1158,1591,1641,1672,1836],false⟩)) else (if n < 321 then (if n < 320 then ⟨[100,629],[632],false⟩ else ⟨[],[],false⟩) else (if n < 322 then ⟨[601,855,862,942,949,1015,1066,1186,1193,1200],[630,1085,1331,1403],false⟩ else ⟨[637],[640],false⟩))) else (if n < 326 then (if n < 324 then ⟨[],[],false⟩ else (if n < 325 then ⟨[601,855,862,942,1186],[630,1331,1403],false⟩ else ⟨[644],[647],false⟩)) else (if n < 328 then (if n < 327 then ⟨[],[],false⟩ else ⟨[],[262],false⟩) else (if n < 329 then ⟨[115,651],[654],false⟩ else ⟨[],[],false⟩)))) else (if n < 337 then (if n < 333 then (if n < 331 then ⟨[],[67,289,343,454,691,883,1251,1812],false⟩ else (if n < 332 then ⟨[382,665],[668],false⟩ else ⟨[],[],false⟩)) else (if n < 335 then (if n < 334 then ⟨[965,1516,1695],[666,781,789,796,909,1035,1042,1125,1162,1169,1176,1204,1324,1369,1422,1470,1673,1765],false⟩ else ⟨[673],[676],false⟩) else (if n < 336 then ⟨[],[],false⟩ else ⟨[965,1516,1695],[666,781,789,796,909,1035,1042,1125,1162,1169,1176,1204,1324,1369,1422,1470,1673,1765],false⟩))) else (if n < 341 then (if n < 339 then (if n < 338 then ⟨[680],[683],false⟩ else ⟨[],[],false⟩) else (if n < 340 then ⟨[719,726,733,748,755,762,965,1059,1096,1144,1439,1516,1603,1695],[666,781,789,796,909,1035,1042,1118,1125,1162,1169,1176,1204,1324,1343,1369,1417,1422,1470,1673,1727,1765,1802],false⟩ else ⟨[687],[690],false⟩)) else (if n < 343 then (if n < 342 then ⟨[],[],false⟩ else ⟨[965,1516,1695],[666,781,789,796,909,1035,1042,1125,1162,1169,1176,1204,1324,1369,1422,1470,1673,1765],false⟩) else (if n < 344 then ⟨[694],[697],false⟩ else ⟨[],[],false⟩))))))) else (if n < 402 then (if n < 373 then (if n < 359 then (if n < 352 then (if n < 348 then (if n < 346 then ⟨[965,1516,1695],[666,781,789,796,909,1035,1042,1125,1162,1169,1176,1204,1324,1369,1422,1470,1673,1765],false⟩ else (if n < 347 then ⟨[701],[704],false⟩ else ⟨[],[],false⟩)) else (if n < 350 then (if n < 349 then ⟨[965,1516,1695],[666,781,789,796,909,1035,1042,1125,1162,1169,1176,1204,1324,1369,1422,1470,1673,1765],false⟩ else ⟨[708],[711],false⟩) else (if n < 351 then ⟨[],[],false⟩ else ⟨[],[265,499],false⟩))) else (if n < 355 then (if n < 353 then ⟨[502,715],[718],false⟩ else (if n < 354 then ⟨[],[],false⟩ else ⟨[],[265,499],false⟩)) else (if n < 357 then (if n < 356 then ⟨[502,722],[725],false⟩ else ⟨[],[],false⟩) else (if n < 358 then ⟨[],[265,499],false⟩ else ⟨[502,729],[732],false⟩)))) else (if n < 366 then (if n < 362 then (if n < 360 then ⟨[],[],false⟩ else (if n < 361 then ⟨[],[265,499],false⟩ else ⟨[502,744],[747],false⟩)) else (if n < 364 then (if n < 363 then ⟨[],[],false⟩ else ⟨[],[265,499],false⟩) else (if n < 365 then ⟨[502,751],[754],false⟩ else ⟨[],[],false⟩))) else (if n < 369 then (if n < 367 then ⟨[],[265,499],false⟩ else (if n < 368 then ⟨[502,758],[761],false⟩ else ⟨[],[],false⟩)) else (if n < 371 then (if n < 370 then ⟨[1648],[1298,1417],false⟩ else ⟨[765],[768],false⟩) else (if n < 372 then ⟨[],[],false⟩ else ⟨[],[58,1452,1466],false⟩))))) else (if n < 387 then (if n < 380 then (if n < 376 then (if n < 374 then ⟨[10,772],[775],false⟩ else (if n < 375 then ⟨[],[],false⟩ else ⟨[],[67,289,334,340,343,346,349,415,421,478,514,987,994,1023,1251],false⟩)) else (if n < 378 then (if n < 377 then ⟨[382,780],[783],false⟩ else ⟨[],[],false⟩) else (if n < 379 then ⟨[],[67,451,454,691,905,1251,1812],false⟩ else ⟨[382,788],[791],false⟩))) else (if n < 383 then (if n < 381 then ⟨[],[],false⟩ else (if n < 382 then ⟨[],[545],false⟩ else ⟨[],[796],false⟩)) else (if n < 385 then (if n < 384 then ⟨[],[],false⟩ else ⟨[121,1826],[962,1364,1513,1692],false⟩) else (if n < 386 then ⟨[800],[803],false⟩ else ⟨[],[],false⟩)))) else (if n < 394 then (if n < 390 then (if n < 388 then ⟨[655,1214,1339,1648],[823,1056,1298,1309,1331,1364,1417,1513,1607],false⟩ else (if n < 389 then ⟨[807],[810],false⟩ else ⟨[],[],false⟩)) else (if n < 392 then (if n < 391 then ⟨[],[64,244,394,741,819,1137,1454,1531],false⟩ else ⟨[136,822],[825],false⟩) else (if n < 393 then ⟨[],[],false⟩ else ⟨[1059],[1343,1417],false⟩))) else (if n < 398 then (if n < 396 then (if n < 395 then ⟨[830],[833],false⟩ else ⟨[],[],false⟩) else (if n < 397 then ⟨[],[13],false⟩ else ⟨[55,837],[840],false⟩)) else (if n < 400 then (if n < 399 then ⟨[],[],false⟩ else ⟨[855,862,942],[1331,1403],false⟩) else (if n < 401 then ⟨[844],[847],false⟩ else ⟨[],[],false⟩)))))) else (if n < 431 then (if n < 416 then (if n < 409 then (if n < 405 then (if n < 403 then ⟨[],[250],false⟩ else (if n < 404 then ⟨[10,851],[854],false⟩ else ⟨[],[],false⟩)) else (if n < 407 then (if n < 406 then ⟨[],[250],false⟩ else ⟨[10,858],[861],false⟩) else (if n < 408 then ⟨[],[],false⟩ else ⟨[979],[1376,1458],false⟩))) else (if n < 412 then (if n < 410 then ⟨[865],[868],false⟩ else (if n < 411 then ⟨[],[],false⟩ else ⟨[],[70],false⟩)) else (if n < 414 then (if n < 413 then ⟨[55,872],[875],false⟩ else ⟨[],[],false⟩) else (if n < 415 then ⟨[965,1516,1695],[666,781,789,796,909,1035,1042,1125,1162,1169,1176,1204,1324,1369,1422,1470,1673,1765],false⟩ else ⟨[879],[882],false⟩)))) else (if n < 423 then (if n < 419 then (if n < 417 then ⟨[],[],false⟩ else (if n < 418 then ⟨[],[220,322,855,1186,1287,1681],false⟩ else ⟨[28,886],[889],false⟩)) else (if n < 421 then (if n < 420 then ⟨[],[],false⟩ else ⟨[965,1059,1439,1516,1603,1695],[666,781,789,796,909,1035,1042,1125,1162,1169,1176,1204,1324,1343,1369,1417,1422,1470,1673,1727,1765],false⟩) else (if n < 422 then ⟨[901],[904],false⟩ else ⟨[],[],false⟩))) else (if n < 427 then (if n < 425 then (if n < 424 then ⟨[],[280,292,427,811,1081,1237,1567,1737],false⟩ else ⟨[235,908],[911],false⟩) else (if n < 426 then ⟨[],[],false⟩ else ⟨[1516],[909,1035,1042,1162,1324,1369,1422,1673,1765],false⟩)) else (if n < 429 then (if n < 428 then ⟨[916],[919],false⟩ else ⟨[],[],false⟩) else (if n < 430 then ⟨[],[58,1452,1466],false⟩ else ⟨[10,923],[926],false⟩))))) else (if n < 445 then (if n < 438 then (if n < 434 then (if n < 432 then ⟨[],[],false⟩ else (if n < 433 then ⟨[1648],[1298,1417],false⟩ else ⟨[931],[934],false⟩)) else (if n < 436 then (if n < 435 then ⟨[],[],false⟩ else ⟨[],[250],false⟩) else (if n < 437 then ⟨[10,938],[941],false⟩ else ⟨[],[],false⟩))) else (if n < 441 then (if n < 439 then ⟨[],[322,496,585,617,855,1186,1287],false⟩ else (if n < 440 then ⟨[28,945],[948],false⟩ else ⟨[],[],false⟩)) else (if n < 443 then (if n < 442 then ⟨[],[400,776],false⟩ else ⟨[10,953],[956],false⟩) else (if n < 444 then ⟨[],[],false⟩ else ⟨[],[385],false⟩)))) else (if n < 452 then (if n < 448 then (if n < 446 then ⟨[115,961],[964],false⟩ else (if n < 447 then ⟨[],[],false⟩ else ⟨[965,1695],[666,781,789,796,1125,1169,1176,1204,1470],false⟩)) else (if n < 450 then (if n < 449 then ⟨[968],[971],false⟩ else ⟨[],[],false⟩) else (if n < 451 then ⟨[965,1695],[666,781,789,796,1125,1169,1176,1204,1470],false⟩ else ⟨[983],[986],false⟩))) else (if n < 456 then (if n < 454 then (if n < 453 then ⟨[],[],false⟩ else ⟨[965,1695],[666,781,789,796,1125,1169,1176,1204,1470],false⟩) else (if n < 455 then ⟨[990],[993],false⟩ else ⟨[],[],false⟩)) else (if n < 458 then (if n < 457 then ⟨[322,496,517,585,593,609,617,625,855,890,1030,1186,1193,1200,1287],[630,976,1085,1331,1403],false⟩ else ⟨[997],[1000],false⟩) else (if n < 459 then ⟨[],[],false⟩ else ⟨[],[112],false⟩))))))))) else (if n < 690 then (if n < 575 then (if n < 517 then (if n < 488 then (if n < 474 then (if n < 467 then (if n < 463 then (if n < 461 then ⟨[268,1004],[1007],false⟩ else (if n < 462 then ⟨[],[],false⟩ else ⟨[],[496,517,617,890],false⟩)) else (if n < 465 then (if n < 464 then ⟨[28,1011],[1014],false⟩ else ⟨[],[],false⟩) else (if n < 466 then ⟨[965,1695],[666,781,789,796,1125,1169,1176,1204,1470],false⟩ else ⟨[1019],[1022],false⟩))) else (if n < 470 then (if n < 468 then ⟨[],[],false⟩ else (if n < 469 then ⟨[],[220,322,855,1186,1287,1681],false⟩ else ⟨[28,1026],[1029],false⟩)) else (if n < 472 then (if n < 471 then ⟨[],[],false⟩ else ⟨[],[337],false⟩) else (if n < 473 then ⟨[235,1034],[1037],false⟩ else ⟨[],[],false⟩)))) else (if n < 481 then (if n < 477 then (if n < 475 then ⟨[],[337],false⟩ else (if n < 476 then ⟨[235,1041],[1044],false⟩ else ⟨[],[],false⟩)) else (if n < 479 then (if n < 478 then ⟨[965,1516,1695],[666,781,789,796,909,1035,1042,1125,1162,1169,1176,1204,1324,1369,1422,1470,1673,1765],false⟩ else ⟨[1048],[1051],false⟩) else (if n < 480 then ⟨[],[],false⟩ else ⟨[],[517,890],false⟩))) else (if n < 484 then (if n < 482 then ⟨[28,1062],[1065],false⟩ else (if n < 483 then ⟨[],[],false⟩ else ⟨[],[112],false⟩)) else (if n < 486 then (if n < 485 then ⟨[268,1070],[1073],false⟩ else ⟨[],[],false⟩) else (if n < 487 then ⟨[655,1214,1339,1648],[823,1056,1298,1309,1331,1364,1417,1513,1607],false⟩ else ⟨[1077],[1080],false⟩))))) else (if n < 502 then (if n < 495 then (if n < 491 then (if n < 489 then ⟨[],[],false⟩ else (if n < 490 then ⟨[],[16,34,37,588,596,604,612,620,628,641,893,952,1018,1033,1069,1103,1158],false⟩ else ⟨[100,1084],[1087],false⟩)) else (if n < 493 then (if n < 492 then ⟨[],[],false⟩ else ⟨[],[265,499],false⟩) else (if n < 494 then ⟨[502,1092],[1095],false⟩ else ⟨[],[],false⟩))) else (if n < 498 then (if n < 496 then ⟨[601,1186,1193,1200],[630,1085,1331],false⟩ else (if n < 497 then ⟨[1099],[1102],false⟩ else ⟨[],[],false⟩)) else (if n < 500 then (if n < 499 then ⟨[1294],[716,723,730,745,752,759,1093,1113,1141],false⟩ else ⟨[1106],[1109],false⟩) else (if n < 501 then ⟨[],[],false⟩ else ⟨[],[548],false⟩)))) else (if n < 509 then (if n < 505 then (if n < 503 then ⟨[],[1113],false⟩ else (if n < 504 then ⟨[],[],false⟩ else ⟨[],[190],false⟩)) else (if n < 507 then (if n < 506 then ⟨[136,1117],[1120],false⟩ else ⟨[],[],false⟩) else (if n < 508 then ⟨[],[451,454,466,691,905,1151,1251,1812],false⟩ else ⟨[382,1124],[1127],false⟩))) else (if n < 513 then (if n < 511 then (if n < 510 then ⟨[],[],false⟩ else ⟨[],[265,499],false⟩) else (if n < 512 then ⟨[502,1140],[1143],false⟩ else ⟨[],[],false⟩)) else (if n < 515 then (if n < 514 then ⟨[965,1059,1439,1516,1603,1695],[666,781,789,796,909,1035,1042,1125,1162,1169,1176,1204,1324,1343,1369,1417,1422,1470,1673,1727,1765],false⟩ else ⟨[1147],[1150],false⟩) else (if n < 516 then ⟨[],[],false⟩ else ⟨[1186,1193,1200],[630,1085,1331],false⟩)))))) else (if n < 546 then (if n < 531 then (if n < 524 then (if n < 520 then (if n < 518 then ⟨[1154],[1157],false⟩ else (if n < 519 then ⟨[],[],false⟩ else ⟨[],[337],false⟩)) else (if n < 522 then (if n < 521 then ⟨[235,1161],[1164],false⟩ else ⟨[],[],false⟩) else (if n < 523 then ⟨[],[448],false⟩ else ⟨[382,1168],[1171],false⟩))) else (if n < 527 then (if n < 525 then ⟨[],[],false⟩ else (if n < 526 then ⟨[],[448],false⟩ else ⟨[382,1175],[1178],false⟩)) else (if n < 529 then (if n < 528 then ⟨[],[],false⟩ else ⟨[],[457],false⟩) else (if n < 530 then ⟨[28,1182],[1185],false⟩ else ⟨[],[],false⟩)))) else (if n < 538 then (if n < 534 then (if n < 532 then ⟨[],[457],false⟩ else (if n < 533 then ⟨[28,1189],[1192],false⟩ else ⟨[],[],false⟩)) else (if n < 536 then (if n < 535 then ⟨[],[457],false⟩ else ⟨[28,1196],[1199],false⟩) else (if n < 537 then ⟨[],[],false⟩ else ⟨[],[448],false⟩))) else (if n < 542 then (if n < 540 then (if n < 539 then ⟨[382,1203],[1206],false⟩ else ⟨[],[],false⟩) else (if n < 541 then ⟨[],[],true⟩ else ⟨[1,542],[],false⟩)) else (if n < 544 then (if n < 543 then ⟨[543],[],false⟩ else ⟨[544],[],false⟩) else (if n < 545 then ⟨[],[540],false⟩ else ⟨[546],[],false⟩))))) else (if n < 560 then (if n < 553 then (if n < 549 then (if n < 547 then ⟨[157,331,376,379,508,523,526,538,547],[],false⟩ else (if n < 548 then ⟨[],[55,73,688,880,902,984,991,1020,1148,1248,1809,1822],false⟩ else ⟨[549],[],false⟩)) else (if n < 551 then (if n < 550 then ⟨[505,550],[],false⟩ else ⟨[],[55,1290],false⟩) else (if n < 552 then ⟨[552],[],false⟩ else ⟨[91,553],[],false⟩))) else (if n < 556 then (if n < 554 then ⟨[],[19,55,658,737,1133,1450,1477,1519],false⟩ else (if n < 555 then ⟨[555],[],false⟩ else ⟨[106,556],[],false⟩)) else (if n < 558 then (if n < 557 then ⟨[],[19,55,148,658,831,1234,1241,1450,1699],false⟩ else ⟨[558],[],false⟩) else (if n < 559 then ⟨[256,559],[],false⟩ else ⟨[],[55,1290],false⟩)))) else (if n < 567 then (if n < 563 then (if n < 561 then ⟨[561],[],false⟩ else (if n < 562 then ⟨[88,562],[],false⟩ else ⟨[],[19,55,175,540,658,737,1133,1419,1450,1519,1527,1705],false⟩)) else (if n < 565 then (if n < 564 then ⟨[564],[],false⟩ else ⟨[97,118,139,271,424,472,475,520,565],[],false⟩) else (if n < 566 then ⟨[],[55,73,148,658,766,808,917,1078,1234,1248,1549,1564,1734,1787,1816],false⟩ else ⟨[567],[],false⟩))) else (if n < 571 then (if n < 569 then (if n < 568 then ⟨[124,568],[],false⟩ else ⟨[],[115,268,502,651,751,1004,1335,1428,1512,1644,1691,1719],false⟩) else (if n < 570 then ⟨[570],[],false⟩ else ⟨[157,331,376,379,508,523,526,538,571],[],false⟩)) else (if n < 573 then (if n < 572 then ⟨[],[55,73,688,880,902,984,991,1020,1148,1248,1549,1809,1822],false⟩ else ⟨[573],[],false⟩) else (if n < 574 then ⟨[286,574],[],false⟩ else ⟨[],[55,1290],false⟩))))))) else (if n < 632 then (if n < 603 then (if n < 589 then (if n < 582 then (if n < 578 then (if n < 576 then ⟨[576],[],false⟩ else (if n < 577 then ⟨[391,577],[],false⟩ else ⟨[],[19,46,55,175,737,815,837,1133,1333,1419,1450,1519,1527,1705],false⟩)) else (if n < 580 then (if n < 579 then ⟨[579],[],false⟩ else ⟨[4,580],[],false⟩) else (if n < 581 then ⟨[],[544],false⟩ else ⟨[],[582],false⟩))) else (if n < 585 then (if n < 583 then ⟨[583],[],false⟩ else (if n < 584 then ⟨[328],[],false⟩ else ⟨[585],[],false⟩)) else (if n < 587 then (if n < 586 then ⟨[301,586],[587],false⟩ else ⟨[],[100,629,1084,1402],false⟩) else (if n < 588 then ⟨[37,588],[],false⟩ else ⟨[631,977,1086,1332,1389,1404,1418],[],false⟩)))) else (if n < 596 then (if n < 592 then (if n < 590 then ⟨[],[590],false⟩ else (if n < 591 then ⟨[591],[],false⟩ else ⟨[328],[],false⟩)) else (if n < 594 then (if n < 593 then ⟨[593],[],false⟩ else ⟨[304,594],[595],false⟩) else (if n < 595 then ⟨[],[100,629,1084],false⟩ else ⟨[37,596],[],false⟩))) else (if n < 599 then (if n < 597 then ⟨[631,977,1086,1332,1404],[],false⟩ else (if n < 598 then ⟨[],[598],false⟩ else ⟨[599],[],false⟩)) else (if n < 601 then (if n < 600 then ⟨[328],[],false⟩ else ⟨[601],[],false⟩) else (if n < 602 then ⟨[307,602],[603],false⟩ else ⟨[],[100,629,1084],false⟩))))) else (if n < 617 then (if n < 610 then (if n < 606 then (if n < 604 then ⟨[37,604],[],false⟩ else (if n < 605 then ⟨[631,977,1086,1332,1404],[],false⟩ else ⟨[],[606],false⟩)) else (if n < 608 then (if n < 607 then ⟨[607],[],false⟩ else ⟨[328],[],false⟩) else (if n < 609 then ⟨[609],[],false⟩ else ⟨[310,610],[611],false⟩))) else (if n < 613 then (if n < 611 then ⟨[],[100,629,1084],false⟩ else (if n < 612 then ⟨[37,612],[],false⟩ else ⟨[631,977,1086,1332,1404],[],false⟩)) else (if n < 615 then (if n < 614 then ⟨[],[614],false⟩ else ⟨[615],[],false⟩) else (if n < 616 then ⟨[328],[],false⟩ else ⟨[617],[],false⟩)))) else (if n < 624 then (if n < 620 then (if n < 618 then ⟨[313,618],[619],false⟩ else (if n < 619 then ⟨[],[100,629,1084],false⟩ else ⟨[37,620],[],false⟩)) else (if n < 622 then (if n < 621 then ⟨[631,977,1086,1332,1404],[],false⟩ else ⟨[],[622],false⟩) else (if n < 623 then ⟨[623],[],false⟩ else ⟨[328],[],false⟩))) else (if n < 628 then (if n < 626 then (if n < 625 then ⟨[625],[],false⟩ else ⟨[316,626],[627],false⟩) else (if n < 627 then ⟨[],[100,629,1084],false⟩ else ⟨[37,628],[],false⟩)) else (if n < 630 then (if n < 629 then ⟨[631,977,1086,1332,1404],[],false⟩ else ⟨[],[630],false⟩) else (if n < 631 then ⟨[631],[],false⟩ else ⟨[46],[],false⟩)))))) else (if n < 661 then (if n < 646 then (if n < 639 then (if n < 635 then (if n < 633 then ⟨[633],[],false⟩ else (if n < 634 then ⟨[52,634],[635],false⟩ else ⟨[],[100,115,1055,1512,1606],false⟩)) else (if n < 637 then (if n < 636 then ⟨[22,636],[],false⟩ else ⟨[1057,1365],[],false⟩) else (if n < 638 then ⟨[490,638],[639],false⟩ else ⟨[],[28,597,945,1011,1062,1182,1189,1196],false⟩))) else (if n < 642 then (if n < 640 then ⟨[322],[],false⟩ else (if n < 641 then ⟨[641],[],false⟩ else ⟨[397,642],[643],false⟩)) else (if n < 644 then (if n < 643 then ⟨[],[115,1055],false⟩ else ⟨[394],[],false⟩) else (if n < 645 then ⟨[319,645],[646],false⟩ else ⟨[],[28,597,1182,1189,1196],false⟩)))) else (if n < 653 then (if n < 649 then (if n < 647 then ⟨[496],[],false⟩ else (if n < 648 then ⟨[648],[],false⟩ else ⟨[247,649],[650],false⟩)) else (if n < 651 then (if n < 650 then ⟨[],[115,1055],false⟩ else ⟨[244],[],false⟩) else (if n < 652 then ⟨[],[652],false⟩ else ⟨[653],[],false⟩))) else (if n < 657 then (if n < 655 then (if n < 654 then ⟨[460],[],false⟩ else ⟨[655],[],false⟩) else (if n < 656 then ⟨[82,656],[657],false⟩ else ⟨[],[100,975],false⟩)) else (if n < 659 then (if n < 658 then ⟨[49],[],false⟩ else ⟨[],[659],false⟩) else (if n < 660 then ⟨[660],[],false⟩ else ⟨[103],[],false⟩))))) else (if n < 675 then (if n < 668 then (if n < 664 then (if n < 662 then ⟨[662],[],false⟩ else (if n < 663 then ⟨[76,663],[664],false⟩ else ⟨[],[100,115,268,502,715,722,729,744,751,758,1092,1140,1435,1512,1599,1606],false⟩)) else (if n < 666 then (if n < 665 then ⟨[34],[],false⟩ else ⟨[],[666],false⟩) else (if n < 667 then ⟨[667],[],false⟩ else ⟨[445],[],false⟩))) else (if n < 671 then (if n < 669 then ⟨[669],[],false⟩ else (if n < 670 then ⟨[184,670],[671],false⟩ else ⟨[],[100,1261],false⟩)) else (if n < 673 then (if n < 672 then ⟨[181,672],[],false⟩ else ⟨[963,1365,1514,1693],[],false⟩) else (if n < 674 then ⟨[73,674],[675],false⟩ else ⟨[],[55,1283],false⟩)))) else (if n < 682 then (if n < 678 then (if n < 676 then ⟨[121],[],false⟩ else (if n < 677 then ⟨[677],[],false⟩ else ⟨[295,678],[679],false⟩)) else (if n < 680 then (if n < 679 then ⟨[],[115,961,1691],false⟩ else ⟨[334],[],false⟩) else (if n < 681 then ⟨[148,681],[682],false⟩ else ⟨[],[55,1283],false⟩))) else (if n < 686 then (if n < 684 then (if n < 683 then ⟨[205],[],false⟩ else ⟨[684],[],false⟩) else (if n < 685 then ⟨[187,685],[686],false⟩ else ⟨[],[115,961,1691],false⟩)) else (if n < 688 then (if n < 687 then ⟨[448],[],false⟩ else ⟨[73,688],[689],false⟩) else (if n < 689 then ⟨[],[55,872,1283,1483],false⟩ else ⟨[121],[],false⟩)))))))) else (if n < 805 then (if n < 747 then (if n < 718 then (if n < 704 then (if n < 697 then (if n < 693 then (if n < 691 then ⟨[691],[],false⟩ else (if n < 692 then ⟨[295,692],[693],false⟩ else ⟨[],[115,961,1512,1691],false⟩)) else (if n < 695 then (if n < 694 then ⟨[340],[],false⟩ else ⟨[73,695],[696],false⟩) else (if n < 696 then ⟨[],[55,1283],false⟩ else ⟨[121],[],false⟩))) else (if n < 700 then (if n < 698 then ⟨[698],[],false⟩ else (if n < 699 then ⟨[295,699],[700],false⟩ else ⟨[],[115,961,1691],false⟩)) else (if n < 702 then (if n < 701 then ⟨[343],[],false⟩ else ⟨[73,702],[703],false⟩) else (if n < 703 then ⟨[],[55,1283],false⟩ else ⟨[121],[],false⟩)))) else (if n < 711 then (if n < 707 then (if n < 705 then ⟨[705],[],false⟩ else (if n < 706 then ⟨[295,706],[707],false⟩ else ⟨[],[115,961,1691],false⟩)) else (if n < 709 then (if n < 708 then ⟨[346],[],false⟩ else ⟨[73,709],[710],false⟩) else (if n < 710 then ⟨[],[55,1283],false⟩ else ⟨[121],[],false⟩))) else (if n < 714 then (if n < 712 then ⟨[712],[],false⟩ else (if n < 713 then ⟨[295,713],[714],false⟩ else ⟨[],[115,961,1691],false⟩)) else (if n < 716 then (if n < 715 then ⟨[349],[],false⟩ else ⟨[],[716],false⟩) else (if n < 717 then ⟨[717],[],false⟩ else ⟨[352],[],false⟩))))) else (if n < 732 then (if n < 725 then (if n < 721 then (if n < 719 then ⟨[719],[],false⟩ else (if n < 720 then ⟨[412,720],[721],false⟩ else ⟨[],[100,975],false⟩)) else (if n < 723 then (if n < 722 then ⟨[409],[],false⟩ else ⟨[],[723],false⟩) else (if n < 724 then ⟨[724],[],false⟩ else ⟨[355],[],false⟩))) else (if n < 728 then (if n < 726 then ⟨[726],[],false⟩ else (if n < 727 then ⟨[412,727],[728],false⟩ else ⟨[],[100,975],false⟩)) else (if n < 730 then (if n < 729 then ⟨[409],[],false⟩ else ⟨[],[730],false⟩) else (if n < 731 then ⟨[731],[],false⟩ else ⟨[358],[],false⟩)))) else (if n < 739 then (if n < 735 then (if n < 733 then ⟨[733],[],false⟩ else (if n < 734 then ⟨[412,734],[735],false⟩ else ⟨[],[100,975],false⟩)) else (if n < 737 then (if n < 736 then ⟨[409],[],false⟩ else ⟨[19,737],[738],false⟩) else (if n < 738 then ⟨[],[55,115,268,540,872,1210,1283,1335,1483,1644,1772],false⟩ else ⟨[58,739],[],false⟩))) else (if n < 743 then (if n < 741 then (if n < 740 then ⟨[238],[],false⟩ else ⟨[741],[],false⟩) else (if n < 742 then ⟨[31,742],[743],false⟩ else ⟨[],[55,115,268,502,540,651,722,729,1210,1335,1428,1512,1644,1691,1772],false⟩)) else (if n < 745 then (if n < 744 then ⟨[193],[],false⟩ else ⟨[],[745],false⟩) else (if n < 746 then ⟨[746],[],false⟩ else ⟨[361],[],false⟩)))))) else (if n < 776 then (if n < 761 then (if n < 754 then (if n < 750 then (if n < 748 then ⟨[748],[],false⟩ else (if n < 749 then ⟨[412,749],[750],false⟩ else ⟨[],[100,975],false⟩)) else (if n < 752 then (if n < 751 then ⟨[409],[],false⟩ else ⟨[],[752],false⟩) else (if n < 753 then ⟨[753],[],false⟩ else ⟨[364],[],false⟩))) else (if n < 757 then (if n < 755 then ⟨[755],[],false⟩ else (if n < 756 then ⟨[412,756],[757],false⟩ else ⟨[],[100,975],false⟩)) else (if n < 759 then (if n < 758 then ⟨[409],[],false⟩ else ⟨[],[759],false⟩) else (if n < 760 then ⟨[760],[],false⟩ else ⟨[367],[],false⟩)))) else (if n < 768 then (if n < 764 then (if n < 762 then ⟨[762],[],false⟩ else (if n < 763 then ⟨[412,763],[764],false⟩ else ⟨[],[100,975],false⟩)) else (if n < 766 then (if n < 765 then ⟨[409],[],false⟩ else ⟨[148,766],[767],false⟩) else (if n < 767 then ⟨[],[55,1283],false⟩ else ⟨[205],[],false⟩))) else (if n < 772 then (if n < 770 then (if n < 769 then ⟨[769],[],false⟩ else ⟨[187,770],[771],false⟩) else (if n < 771 then ⟨[],[115,1512],false⟩ else ⟨[415],[],false⟩)) else (if n < 774 then (if n < 773 then ⟨[],[773],false⟩ else ⟨[774],[],false⟩) else (if n < 775 then ⟨[223],[],false⟩ else ⟨[776],[],false⟩))))) else (if n < 790 then (if n < 783 then (if n < 779 then (if n < 777 then ⟨[418,777],[778],false⟩ else (if n < 778 then ⟨[],[100,1402],false⟩ else ⟨[16,779],[],false⟩)) else (if n < 781 then (if n < 780 then ⟨[1389,1418],[],false⟩ else ⟨[],[781],false⟩) else (if n < 782 then ⟨[782],[],false⟩ else ⟨[445],[],false⟩))) else (if n < 786 then (if n < 784 then ⟨[784],[],false⟩ else (if n < 785 then ⟨[184,785],[786],false⟩ else ⟨[],[100,1261],false⟩)) else (if n < 788 then (if n < 787 then ⟨[181,787],[],false⟩ else ⟨[963,1365,1514,1693],[],false⟩) else (if n < 789 then ⟨[],[789],false⟩ else ⟨[790],[],false⟩)))) else (if n < 797 then (if n < 793 then (if n < 791 then ⟨[445],[],false⟩ else (if n < 792 then ⟨[792],[],false⟩ else ⟨[184,793],[794],false⟩)) else (if n < 795 then (if n < 794 then ⟨[],[100,1261],false⟩ else ⟨[181,795],[],false⟩) else (if n < 796 then ⟨[963,1365,1514,1693],[],false⟩ else ⟨[797],[],false⟩))) else (if n < 801 then (if n < 799 then (if n < 798 then ⟨[798],[799],false⟩ else ⟨[],[382,665,780,788,1124,1168,1175,1203,1469],false⟩) else (if n < 800 then ⟨[13],[],false⟩ else ⟨[43,801],[802],false⟩)) else (if n < 803 then (if n < 802 then ⟨[],[10,130,772,1381],false⟩ else ⟨[70],[],false⟩) else (if n < 804 then ⟨[804],[],false⟩ else ⟨[85,805],[806],false⟩))))))) else (if n < 862 then (if n < 833 then (if n < 819 then (if n < 812 then (if n < 808 then (if n < 806 then ⟨[],[268,1070,1599,1779],false⟩ else (if n < 807 then ⟨[190],[],false⟩ else ⟨[148,808],[809],false⟩)) else (if n < 810 then (if n < 809 then ⟨[],[10,55,1283,1584],false⟩ else ⟨[205],[],false⟩) else (if n < 811 then ⟨[811],[],false⟩ else ⟨[187,812],[813],false⟩))) else (if n < 815 then (if n < 813 then ⟨[],[115,268,1055,1435,1512,1599],false⟩ else (if n < 814 then ⟨[421],[],false⟩ else ⟨[19,815],[816],false⟩)) else (if n < 817 then (if n < 816 then ⟨[],[55,115,268,540,651,1210,1335,1644,1772],false⟩ else ⟨[58,817],[],false⟩) else (if n < 818 then ⟨[238],[],false⟩ else ⟨[819],[],false⟩)))) else (if n < 826 then (if n < 822 then (if n < 820 then ⟨[31,820],[821],false⟩ else (if n < 821 then ⟨[],[55,115,651,1210,1335,1644],false⟩ else ⟨[487],[],false⟩)) else (if n < 824 then (if n < 823 then ⟨[],[823],false⟩ else ⟨[824],[],false⟩) else (if n < 825 then ⟨[175],[],false⟩ else ⟨[826],[],false⟩))) else (if n < 829 then (if n < 827 then ⟨[127,827],[828],false⟩ else (if n < 828 then ⟨[],[100,1606],false⟩ else ⟨[94,829],[],false⟩)) else (if n < 831 then (if n < 830 then ⟨[653,717,724,731,746,753,1006,1094,1114,1212,1219,1285,1337,1365,1430,1514,1601,1646,1693,1721,1755,1774,1781],[],false⟩ else ⟨[19,831],[832],false⟩) else (if n < 832 then ⟨[],[55,1283],false⟩ else ⟨[58],[],false⟩))))) else (if n < 847 then (if n < 840 then (if n < 836 then (if n < 834 then ⟨[834],[],false⟩ else (if n < 835 then ⟨[31,835],[836],false⟩ else ⟨[],[115,1512],false⟩)) else (if n < 838 then (if n < 837 then ⟨[427],[],false⟩ else ⟨[],[838],false⟩) else (if n < 839 then ⟨[839],[],false⟩ else ⟨[103],[],false⟩))) else (if n < 843 then (if n < 841 then ⟨[841],[],false⟩ else (if n < 842 then ⟨[430,842],[843],false⟩ else ⟨[],[100,1606],false⟩)) else (if n < 845 then (if n < 844 then ⟨[34],[],false⟩ else ⟨[319,845],[846],false⟩) else (if n < 846 then ⟨[],[28,1182,1189,1196],false⟩ else ⟨[517],[],false⟩)))) else (if n < 854 then (if n < 850 then (if n < 848 then ⟨[848],[],false⟩ else (if n < 849 then ⟨[247,849],[850],false⟩ else ⟨[],[115,1055],false⟩)) else (if n < 852 then (if n < 851 then ⟨[244],[],false⟩ else ⟨[],[852],false⟩) else (if n < 853 then ⟨[853],[],false⟩ else ⟨[223],[],false⟩))) else (if n < 858 then (if n < 856 then (if n < 855 then ⟨[855],[],false⟩ else ⟨[529,856],[857],false⟩) else (if n < 857 then ⟨[],[100,629],false⟩ else ⟨[16],[],false⟩)) else (if n < 860 then (if n < 859 then ⟨[],[859],false⟩ else ⟨[860],[],false⟩) else (if n < 861 then ⟨[223],[],false⟩ else ⟨[862],[],false⟩)))))) else (if n < 891 then (if n < 876 then (if n < 869 then (if n < 865 then (if n < 863 then ⟨[532,863],[864],false⟩ else (if n < 864 then ⟨[],[100,629],false⟩ else ⟨[16],[],false⟩)) else (if n < 867 then (if n < 866 then ⟨[19,866],[867],false⟩ else ⟨[],[55,1210],false⟩) else (if n < 868 then ⟨[58],[],false⟩ else ⟨[869],[],false⟩))) else (if n < 872 then (if n < 870 then ⟨[31,870],[871],false⟩ else (if n < 871 then ⟨[],[115,1644],false⟩ else ⟨[433],[],false⟩)) else (if n < 874 then (if n < 873 then ⟨[],[873],false⟩ else ⟨[874],[],false⟩) else (if n < 875 then ⟨[103],[],false⟩ else ⟨[876],[],false⟩)))) else (if n < 883 then (if n < 879 then (if n < 877 then ⟨[436,877],[878],false⟩ else (if n < 878 then ⟨[],[100,1402],false⟩ else ⟨[34],[],false⟩)) else (if n < 881 then (if n < 880 then ⟨[73,880],[881],false⟩ else ⟨[],[55,1283],false⟩) else (if n < 882 then ⟨[121],[],false⟩ else ⟨[883],[],false⟩))) else (if n < 887 then (if n < 885 then (if n < 884 then ⟨[295,884],[885],false⟩ else ⟨[],[115,961,1691],false⟩) else (if n < 886 then ⟨[415],[],false⟩ else ⟨[],[887],false⟩)) else (if n < 889 then (if n < 888 then ⟨[888],[],false⟩ else ⟨[328],[],false⟩) else (if n < 890 then ⟨[890],[],false⟩ else ⟨[418,891],[892],false⟩))))) else (if n < 905 then (if n < 898 then (if n < 894 then (if n < 892 then ⟨[],[100,629,1084],false⟩ else (if n < 893 then ⟨[37,893],[],false⟩ else ⟨[631,977,1086,1332,1404],[],false⟩)) else (if n < 896 then (if n < 895 then ⟨[43,895],[896],false⟩ else ⟨[],[10,115,130,540,1223,1268,1593,1677],false⟩) else (if n < 897 then ⟨[70],[],false⟩ else ⟨[898],[],false⟩))) else (if n < 901 then (if n < 899 then ⟨[85,899],[900],false⟩ else (if n < 900 then ⟨[],[115,268,502,715,722,729,744,751,758,1004,1092,1335,1428,1599,1719,1779],false⟩ else ⟨[190],[],false⟩)) else (if n < 903 then (if n < 902 then ⟨[73,902],[903],false⟩ else ⟨[],[55,1283,1483],false⟩) else (if n < 904 then ⟨[121],[],false⟩ else ⟨[905],[],false⟩)))) else (if n < 912 then (if n < 908 then (if n < 906 then ⟨[295,906],[907],false⟩ else (if n < 907 then ⟨[],[115,961,1512,1691],false⟩ else ⟨[421],[],false⟩)) else (if n < 910 then (if n < 909 then ⟨[],[909],false⟩ else ⟨[910],[],false⟩) else (if n < 911 then ⟨[241],[],false⟩ else ⟨[912],[],false⟩))) else (if n < 916 then (if n < 914 then (if n < 913 then ⟨[166,913],[914],false⟩ else ⟨[],[100,1442],false⟩) else (if n < 915 then ⟨[109,915],[],false⟩ else ⟨[717,724,731,746,753,760,963,1057,1094,1114,1142,1365,1430,1437,1514,1601,1693,1755],[],false⟩)) else (if n < 918 then (if n < 917 then ⟨[148,917],[918],false⟩ else ⟨[],[55,1283],false⟩) else (if n < 919 then ⟨[205],[],false⟩ else ⟨[920],[],false⟩)))))))))) else (if n < 1380 then (if n < 1150 then (if n < 1035 then (if n < 977 then (if n < 948 then (if n < 934 then (if n < 927 then (if n < 923 then (if n < 921 then ⟨[187,921],[922],false⟩ else (if n < 922 then ⟨[],[115,1691],false⟩ else ⟨[466],[],false⟩)) else (if n < 925 then (if n < 924 then ⟨[],[924],false⟩ else ⟨[925],[],false⟩) else (if n < 926 then ⟨[223],[],false⟩ else ⟨[927],[],false⟩))) else (if n < 930 then (if n < 928 then ⟨[469,928],[929],false⟩ else (if n < 929 then ⟨[],[100,1402],false⟩ else ⟨[16,930],[],false⟩)) else (if n < 932 then (if n < 931 then ⟨[1389,1418],[],false⟩ else ⟨[148,932],[933],false⟩) else (if n < 933 then ⟨[],[55,1283],false⟩ else ⟨[205],[],false⟩)))) else (if n < 941 then (if n < 937 then (if n < 935 then ⟨[935],[],false⟩ else (if n < 936 then ⟨[187,936],[937],false⟩ else ⟨[],[115,1512],false⟩)) else (if n < 939 then (if n < 938 then ⟨[478],[],false⟩ else ⟨[],[939],false⟩) else (if n < 940 then ⟨[940],[],false⟩ else ⟨[223],[],false⟩))) else (if n < 944 then (if n < 942 then ⟨[942],[],false⟩ else (if n < 943 then ⟨[535,943],[944],false⟩ else ⟨[],[100,629],false⟩)) else (if n < 946 then (if n < 945 then ⟨[16],[],false⟩ else ⟨[],[946],false⟩) else (if n < 947 then ⟨[947],[],false⟩ else ⟨[328],[],false⟩))))) else (if n < 962 then (if n < 955 then (if n < 951 then (if n < 949 then ⟨[949],[],false⟩ else (if n < 950 then ⟨[439,950],[951],false⟩ else ⟨[],[100,1084],false⟩)) else (if n < 953 then (if n < 952 then ⟨[37,952],[],false⟩ else ⟨[631,1086,1332,1404],[],false⟩) else (if n < 954 then ⟨[],[954],false⟩ else ⟨[955],[],false⟩))) else (if n < 958 then (if n < 956 then ⟨[223],[],false⟩ else (if n < 957 then ⟨[957],[],false⟩ else ⟨[481,958],[959],false⟩)) else (if n < 960 then (if n < 959 then ⟨[],[100,629],false⟩ else ⟨[16,960],[],false⟩) else (if n < 961 then ⟨[1332,1404],[],false⟩ else ⟨[],[962],false⟩)))) else (if n < 969 then (if n < 965 then (if n < 963 then ⟨[963],[],false⟩ else (if n < 964 then ⟨[484],[],false⟩ else ⟨[965],[],false⟩)) else (if n < 967 then (if n < 966 then ⟨[82,966],[967],false⟩ else ⟨[],[100,975],false⟩) else (if n < 968 then ⟨[49],[],false⟩ else ⟨[73,969],[970],false⟩))) else (if n < 973 then (if n < 971 then (if n < 970 then ⟨[],[55,1283],false⟩ else ⟨[121],[],false⟩) else (if n < 972 then ⟨[972],[],false⟩ else ⟨[295,973],[974],false⟩)) else (if n < 975 then (if n < 974 then ⟨[],[115,961],false⟩ else ⟨[448],[],false⟩) else (if n < 976 then ⟨[],[976],false⟩ else ⟨[977],[],false⟩)))))) else (if n < 1006 then (if n < 991 then (if n < 984 then (if n < 980 then (if n < 978 then ⟨[46],[],false⟩ else (if n < 979 then ⟨[979],[],false⟩ else ⟨[52,980],[981],false⟩)) else (if n < 982 then (if n < 981 then ⟨[],[100,1606],false⟩ else ⟨[22,982],[],false⟩) else (if n < 983 then ⟨[717,724,731,746,753,760,1006,1057,1094,1114,1142,1212,1219,1285,1337,1365,1430,1437,1514,1601,1721,1755,1781],[],false⟩ else ⟨[73,984],[985],false⟩))) else (if n < 987 then (if n < 985 then ⟨[],[55,1283],false⟩ else (if n < 986 then ⟨[121],[],false⟩ else ⟨[987],[],false⟩)) else (if n < 989 then (if n < 988 then ⟨[295,988],[989],false⟩ else ⟨[],[115,961],false⟩) else (if n < 990 then ⟨[451],[],false⟩ else ⟨[73,991],[992],false⟩)))) else (if n < 998 then (if n < 994 then (if n < 992 then ⟨[],[55,1283],false⟩ else (if n < 993 then ⟨[121],[],false⟩ else ⟨[994],[],false⟩)) else (if n < 996 then (if n < 995 then ⟨[295,995],[996],false⟩ else ⟨[],[115,961],false⟩) else (if n < 997 then ⟨[454],[],false⟩ else ⟨[490,998],[999],false⟩))) else (if n < 1002 then (if n < 1000 then (if n < 999 then ⟨[],[10,28,490,581,589,605,613,621,638,851,886,1026,1100,1155,1182,1189,1196],false⟩ else ⟨[457],[],false⟩) else (if n < 1001 then ⟨[1001],[],false⟩ else ⟨[397,1002],[1003],false⟩)) else (if n < 1004 then (if n < 1003 then ⟨[],[115,1055],false⟩ else ⟨[394],[],false⟩) else (if n < 1005 then ⟨[],[1005],false⟩ else ⟨[1006],[],false⟩))))) else (if n < 1020 then (if n < 1013 then (if n < 1009 then (if n < 1007 then ⟨[493],[],false⟩ else (if n < 1008 then ⟨[1008],[],false⟩ else ⟨[163,1009],[1010],false⟩)) else (if n < 1011 then (if n < 1010 then ⟨[],[100,975],false⟩ else ⟨[160],[],false⟩) else (if n < 1012 then ⟨[],[1012],false⟩ else ⟨[1013],[],false⟩))) else (if n < 1016 then (if n < 1014 then ⟨[328],[],false⟩ else (if n < 1015 then ⟨[1015],[],false⟩ else ⟨[463,1016],[1017],false⟩)) else (if n < 1018 then (if n < 1017 then ⟨[],[100,1084],false⟩ else ⟨[37,1018],[],false⟩) else (if n < 1019 then ⟨[631,1086,1332],[],false⟩ else ⟨[73,1020],[1021],false⟩)))) else (if n < 1027 then (if n < 1023 then (if n < 1021 then ⟨[],[55,1283],false⟩ else (if n < 1022 then ⟨[121],[],false⟩ else ⟨[1023],[],false⟩)) else (if n < 1025 then (if n < 1024 then ⟨[295,1024],[1025],false⟩ else ⟨[],[115,961],false⟩) else (if n < 1026 then ⟨[466],[],false⟩ else ⟨[],[1027],false⟩))) else (if n < 1031 then (if n < 1029 then (if n < 1028 then ⟨[1028],[],false⟩ else ⟨[328],[],false⟩) else (if n < 1030 then ⟨[1030],[],false⟩ else ⟨[469,1031],[1032],false⟩)) else (if n < 1033 then (if n < 1032 then ⟨[],[100,629,1084],false⟩ else ⟨[37,1033],[],false⟩) else (if n < 1034 then ⟨[631,977,1086,1332,1404],[],false⟩ else ⟨[],[1035],false⟩))))))) else (if n < 1092 then (if n < 1063 then (if n < 1049 then (if n < 1042 then (if n < 1038 then (if n < 1036 then ⟨[1036],[],false⟩ else (if n < 1037 then ⟨[241],[],false⟩ else ⟨[1038],[],false⟩)) else (if n < 1040 then (if n < 1039 then ⟨[166,1039],[1040],false⟩ else ⟨[],[100,1442],false⟩) else (if n < 1041 then ⟨[109],[],false⟩ else ⟨[],[1042],false⟩))) else (if n < 1045 then (if n < 1043 then ⟨[1043],[],false⟩ else (if n < 1044 then ⟨[241],[],false⟩ else ⟨[1045],[],false⟩)) else (if n < 1047 then (if n < 1046 then ⟨[166,1046],[1047],false⟩ else ⟨[],[100,1442],false⟩) else (if n < 1048 then ⟨[109],[],false⟩ else ⟨[73,1049],[1050],false⟩)))) else (if n < 1056 then (if n < 1052 then (if n < 1050 then ⟨[],[55,1283],false⟩ else (if n < 1051 then ⟨[121],[],false⟩ else ⟨[1052],[],false⟩)) else (if n < 1054 then (if n < 1053 then ⟨[295,1053],[1054],false⟩ else ⟨[],[115,961,1691],false⟩) else (if n < 1055 then ⟨[478],[],false⟩ else ⟨[],[1056],false⟩))) else (if n < 1059 then (if n < 1057 then ⟨[1057],[],false⟩ else (if n < 1058 then ⟨[145],[],false⟩ else ⟨[1059],[],false⟩)) else (if n < 1061 then (if n < 1060 then ⟨[82,1060],[1061],false⟩ else ⟨[],[100,975],false⟩) else (if n < 1062 then ⟨[49],[],false⟩ else ⟨[],[1063],false⟩))))) else (if n < 1077 then (if n < 1070 then (if n < 1066 then (if n < 1064 then ⟨[1064],[],false⟩ else (if n < 1065 then ⟨[328],[],false⟩ else ⟨[1066],[],false⟩)) else (if n < 1068 then (if n < 1067 then ⟨[481,1067],[1068],false⟩ else ⟨[],[100,1084],false⟩) else (if n < 1069 then ⟨[37,1069],[],false⟩ else ⟨[631,1086,1332],[],false⟩))) else (if n < 1073 then (if n < 1071 then ⟨[],[1071],false⟩ else (if n < 1072 then ⟨[1072],[],false⟩ else ⟨[511],[],false⟩)) else (if n < 1075 then (if n < 1074 then ⟨[1074],[],false⟩ else ⟨[163,1075],[1076],false⟩) else (if n < 1076 then ⟨[],[100,975],false⟩ else ⟨[160],[],false⟩)))) else (if n < 1084 then (if n < 1080 then (if n < 1078 then ⟨[148,1078],[1079],false⟩ else (if n < 1079 then ⟨[],[10,55,1283,1584],false⟩ else ⟨[205],[],false⟩)) else (if n < 1082 then (if n < 1081 then ⟨[1081],[],false⟩ else ⟨[187,1082],[1083],false⟩) else (if n < 1083 then ⟨[],[115,268,1055,1435,1512,1599],false⟩ else ⟨[514],[],false⟩))) else (if n < 1088 then (if n < 1086 then (if n < 1085 then ⟨[],[1085],false⟩ else ⟨[1086],[],false⟩) else (if n < 1087 then ⟨[46],[],false⟩ else ⟨[1088],[],false⟩)) else (if n < 1090 then (if n < 1089 then ⟨[52,1089],[1090],false⟩ else ⟨[],[100,115,1055,1512,1606],false⟩) else (if n < 1091 then ⟨[22,1091],[],false⟩ else ⟨[1057,1365],[],false⟩)))))) else (if n < 1121 then (if n < 1106 then (if n < 1099 then (if n < 1095 then (if n < 1093 then ⟨[],[1093],false⟩ else (if n < 1094 then ⟨[1094],[],false⟩ else ⟨[493],[],false⟩)) else (if n < 1097 then (if n < 1096 then ⟨[1096],[],false⟩ else ⟨[412,1097],[1098],false⟩) else (if n < 1098 then ⟨[],[100,975],false⟩ else ⟨[409],[],false⟩))) else (if n < 1102 then (if n < 1100 then ⟨[490,1100],[1101],false⟩ else (if n < 1101 then ⟨[],[28,597,1182,1189,1196],false⟩ else ⟨[496],[],false⟩)) else (if n < 1104 then (if n < 1103 then ⟨[1103],[],false⟩ else ⟨[397,1104],[1105],false⟩) else (if n < 1105 then ⟨[],[115,1055],false⟩ else ⟨[394],[],false⟩)))) else (if n < 1113 then (if n < 1109 then (if n < 1107 then ⟨[43,1107],[1108],false⟩ else (if n < 1108 then ⟨[],[10,1457],false⟩ else ⟨[70],[],false⟩)) else (if n < 1111 then (if n < 1110 then ⟨[1110],[],false⟩ else ⟨[85,1111],[1112],false⟩) else (if n < 1112 then ⟨[],[502,715,722,729,744,751,758,1092,1140],false⟩ else ⟨[190],[],false⟩))) else (if n < 1117 then (if n < 1115 then (if n < 1114 then ⟨[1114],[],false⟩ else ⟨[1115],[1116],false⟩) else (if n < 1116 then ⟨[],[136,1117],false⟩ else ⟨[13],[],false⟩)) else (if n < 1119 then (if n < 1118 then ⟨[],[1118],false⟩ else ⟨[1119],[],false⟩) else (if n < 1120 then ⟨[175],[],false⟩ else ⟨[1121],[],false⟩))))) else (if n < 1135 then (if n < 1128 then (if n < 1124 then (if n < 1122 then ⟨[127,1122],[1123],false⟩ else (if n < 1123 then ⟨[],[100,1606],false⟩ else ⟨[94],[],false⟩)) else (if n < 1126 then (if n < 1125 then ⟨[],[1125],false⟩ else ⟨[1126],[],false⟩) else (if n < 1127 then ⟨[445],[],false⟩ else ⟨[1128],[],false⟩))) else (if n < 1131 then (if n < 1129 then ⟨[184,1129],[1130],false⟩ else (if n < 1130 then ⟨[],[100,1261],false⟩ else ⟨[181,1131],[],false⟩)) else (if n < 1133 then (if n < 1132 then ⟨[963,1365,1514,1693],[],false⟩ else ⟨[19,1133],[1134],false⟩) else (if n < 1134 then ⟨[],[55,540,1210],false⟩ else ⟨[58,1135],[],false⟩)))) else (if n < 1142 then (if n < 1138 then (if n < 1136 then ⟨[238],[],false⟩ else (if n < 1137 then ⟨[1137],[],false⟩ else ⟨[31,1138],[1139],false⟩)) else (if n < 1140 then (if n < 1139 then ⟨[],[55,115,268,540,1210,1335,1644,1772],false⟩ else ⟨[259],[],false⟩) else (if n < 1141 then ⟨[],[1141],false⟩ else ⟨[1142],[],false⟩))) else (if n < 1146 then (if n < 1144 then (if n < 1143 then ⟨[511],[],false⟩ else ⟨[1144],[],false⟩) else (if n < 1145 then ⟨[412,1145],[1146],false⟩ else ⟨[],[100,975],false⟩)) else (if n < 1148 then (if n < 1147 then ⟨[409],[],false⟩ else ⟨[73,1148],[1149],false⟩) else (if n < 1149 then ⟨[],[55,1283,1483],false⟩ else ⟨[121],[],false⟩)))))))) else (if n < 1265 then (if n < 1207 then (if n < 1178 then (if n < 1164 then (if n < 1157 then (if n < 1153 then (if n < 1151 then ⟨[1151],[],false⟩ else (if n < 1152 then ⟨[295,1152],[1153],false⟩ else ⟨[],[115,961,1512,1691],false⟩)) else (if n < 1155 then (if n < 1154 then ⟨[514],[],false⟩ else ⟨[490,1155],[1156],false⟩) else (if n < 1156 then ⟨[],[28,1182,1189,1196],false⟩ else ⟨[517],[],false⟩))) else (if n < 1160 then (if n < 1158 then ⟨[1158],[],false⟩ else (if n < 1159 then ⟨[397,1159],[1160],false⟩ else ⟨[],[115,1055],false⟩)) else (if n < 1162 then (if n < 1161 then ⟨[394],[],false⟩ else ⟨[],[1162],false⟩) else (if n < 1163 then ⟨[1163],[],false⟩ else ⟨[241],[],false⟩)))) else (if n < 1171 then (if n < 1167 then (if n < 1165 then ⟨[1165],[],false⟩ else (if n < 1166 then ⟨[166,1166],[1167],false⟩ else ⟨[],[100,1442],false⟩)) else (if n < 1169 then (if n < 1168 then ⟨[109],[],false⟩ else ⟨[],[1169],false⟩) else (if n < 1170 then ⟨[1170],[],false⟩ else ⟨[445],[],false⟩))) else (if n < 1174 then (if n < 1172 then ⟨[1172],[],false⟩ else (if n < 1173 then ⟨[184,1173],[1174],false⟩ else ⟨[],[100,1261],false⟩)) else (if n < 1176 then (if n < 1175 then ⟨[181],[],false⟩ else ⟨[],[1176],false⟩) else (if n < 1177 then ⟨[1177],[],false⟩ else ⟨[445],[],false⟩))))) else (if n < 1192 then (if n < 1185 then (if n < 1181 then (if n < 1179 then ⟨[1179],[],false⟩ else (if n < 1180 then ⟨[184,1180],[1181],false⟩ else ⟨[],[100,1261],false⟩)) else (if n < 1183 then (if n < 1182 then ⟨[181],[],false⟩ else ⟨[],[1183],false⟩) else (if n < 1184 then ⟨[1184],[],false⟩ else ⟨[328],[],false⟩))) else (if n < 1188 then (if n < 1186 then ⟨[1186],[],false⟩ else (if n < 1187 then ⟨[529,1187],[1188],false⟩ else ⟨[],[100,1084],false⟩)) else (if n < 1190 then (if n < 1189 then ⟨[37],[],false⟩ else ⟨[],[1190],false⟩) else (if n < 1191 then ⟨[1191],[],false⟩ else ⟨[328],[],false⟩)))) else (if n < 1199 then (if n < 1195 then (if n < 1193 then ⟨[1193],[],false⟩ else (if n < 1194 then ⟨[532,1194],[1195],false⟩ else ⟨[],[100,1084],false⟩)) else (if n < 1197 then (if n < 1196 then ⟨[37],[],false⟩ else ⟨[],[1197],false⟩) else (if n < 1198 then ⟨[1198],[],false⟩ else ⟨[328],[],false⟩))) else (if n < 1203 then (if n < 1201 then (if n < 1200 then ⟨[1200],[],false⟩ else ⟨[535,1201],[1202],false⟩) else (if n < 1202 then ⟨[],[100,1084],false⟩ else ⟨[37],[],false⟩)) else (if n < 1205 then (if n < 1204 then ⟨[],[1204],false⟩ else ⟨[1205],[],false⟩) else (if n < 1206 then ⟨[445],[],false⟩ else ⟨[1207],[],false⟩)))))) else (if n < 1236 then (if n < 1221 then (if n < 1214 then (if n < 1210 then (if n < 1208 then ⟨[184,1208],[1209],false⟩ else (if n < 1209 then ⟨[],[100,1261],false⟩ else ⟨[181],[],false⟩)) else (if n < 1212 then (if n < 1211 then ⟨[],[1211],false⟩ else ⟨[1212],[],false⟩) else (if n < 1213 then ⟨[103],[],false⟩ else ⟨[1214],[],false⟩))) else (if n < 1217 then (if n < 1215 then ⟨[202,1215],[1216],false⟩ else (if n < 1216 then ⟨[],[100,540,1402,1606],false⟩ else ⟨[34,1217],[],false⟩)) else (if n < 1219 then (if n < 1218 then ⟨[717,724,731,746,753,760,977,1094,1114,1142,1332,1365,1389,1418,1437,1514,1601,1608,1755],[],false⟩ else ⟨[1219],[],false⟩) else (if n < 1220 then ⟨[1220],[1221],false⟩ else ⟨[],[136,1308],false⟩)))) else (if n < 1228 then (if n < 1224 then (if n < 1222 then ⟨[13],[],false⟩ else (if n < 1223 then ⟨[130,1223],[1224],false⟩ else ⟨[],[10,55,851,858,872,938,953,1283,1483,1584,1665,1829],false⟩)) else (if n < 1226 then (if n < 1225 then ⟨[220],[],false⟩ else ⟨[1226],[],false⟩) else (if n < 1227 then ⟨[178,1227],[1228],false⟩ else ⟨[],[115,268,502,715,722,729,744,751,758,1055,1092,1140,1428,1435,1512,1599],false⟩))) else (if n < 1232 then (if n < 1230 then (if n < 1229 then ⟨[64],[],false⟩ else ⟨[1230],[],false⟩) else (if n < 1231 then ⟨[7],[1231],false⟩ else ⟨[1232],[],false⟩)) else (if n < 1234 then (if n < 1233 then ⟨[540],[],false⟩ else ⟨[148,1234],[1235],false⟩) else (if n < 1235 then ⟨[],[10,55,851,872,1283,1483,1584],false⟩ else ⟨[205],[],false⟩))))) else (if n < 1250 then (if n < 1243 then (if n < 1239 then (if n < 1237 then ⟨[1237],[],false⟩ else (if n < 1238 then ⟨[187,1238],[1239],false⟩ else ⟨[],[115,268,502,715,722,729,744,751,758,1055,1092,1140,1428,1435,1512,1599],false⟩)) else (if n < 1241 then (if n < 1240 then ⟨[67],[],false⟩ else ⟨[19,1241],[1242],false⟩) else (if n < 1242 then ⟨[],[55,872,1283,1483],false⟩ else ⟨[58],[],false⟩))) else (if n < 1246 then (if n < 1244 then ⟨[1244],[],false⟩ else (if n < 1245 then ⟨[31,1245],[1246],false⟩ else ⟨[],[115,1512,1691],false⟩)) else (if n < 1248 then (if n < 1247 then ⟨[292],[],false⟩ else ⟨[73,1248],[1249],false⟩) else (if n < 1249 then ⟨[],[55,872,1283,1483],false⟩ else ⟨[121],[],false⟩)))) else (if n < 1257 then (if n < 1253 then (if n < 1251 then ⟨[1251],[],false⟩ else (if n < 1252 then ⟨[295,1252],[1253],false⟩ else ⟨[],[115,961,1512,1691],false⟩)) else (if n < 1255 then (if n < 1254 then ⟨[67],[],false⟩ else ⟨[130,1255],[1256],false⟩) else (if n < 1256 then ⟨[],[10,28,55,115,130,319,581,589,605,613,621,645,845,851,858,886,938,1026,1223,1283,1638,1677],false⟩ else ⟨[250],[],false⟩))) else (if n < 1261 then (if n < 1259 then (if n < 1258 then ⟨[1258],[],false⟩ else ⟨[178,1259],[1260],false⟩) else (if n < 1260 then ⟨[],[115,268,502,715,722,729,744,751,758,1055,1092,1140,1512,1599],false⟩ else ⟨[64],[],false⟩)) else (if n < 1263 then (if n < 1262 then ⟨[],[1262],false⟩ else ⟨[1263],[],false⟩) else (if n < 1264 then ⟨[46],[],false⟩ else ⟨[1265],[],false⟩))))))) else (if n < 1322 then (if n < 1293 then (if n < 1279 then (if n < 1272 then (if n < 1268 then (if n < 1266 then ⟨[52,1266],[1267],false⟩ else (if n < 1267 then ⟨[],[100,1606],false⟩ else ⟨[22],[],false⟩)) else (if n < 1270 then (if n < 1269 then ⟨[],[1269],false⟩ else ⟨[1270],[],false⟩) else (if n < 1271 then ⟨[223],[],false⟩ else ⟨[1272],[],false⟩))) else (if n < 1275 then (if n < 1273 then ⟨[301,1273],[1274],false⟩ else (if n < 1274 then ⟨[],[100,1402,1606],false⟩ else ⟨[16,1275],[],false⟩)) else (if n < 1277 then (if n < 1276 then ⟨[1389,1418],[],false⟩ else ⟨[43,1277],[1278],false⟩) else (if n < 1278 then ⟨[],[10,115,130,540,1223,1268,1614,1677],false⟩ else ⟨[70],[],false⟩)))) else (if n < 1286 then (if n < 1282 then (if n < 1280 then ⟨[1280],[],false⟩ else (if n < 1281 then ⟨[85,1281],[1282],false⟩ else ⟨[],[115,268,502,715,722,729,744,751,758,1092,1140,1335,1428,1435,1599,1719,1779],false⟩)) else (if n < 1284 then (if n < 1283 then ⟨[190],[],false⟩ else ⟨[],[1284],false⟩) else (if n < 1285 then ⟨[1285],[],false⟩ else ⟨[103],[],false⟩))) else (if n < 1289 then (if n < 1287 then ⟨[1287],[],false⟩ else (if n < 1288 then ⟨[403,1288],[1289],false⟩ else ⟨[],[100,1402],false⟩)) else (if n < 1291 then (if n < 1290 then ⟨[34],[],false⟩ else ⟨[],[1291],false⟩) else (if n < 1292 then ⟨[1292],[],false⟩ else ⟨[103],[],false⟩))))) else (if n < 1307 then (if n < 1300 then (if n < 1296 then (if n < 1294 then ⟨[1294],[],false⟩ else (if n < 1295 then ⟨[151,1295],[1296],false⟩ else ⟨[],[100,1606],false⟩)) else (if n < 1298 then (if n < 1297 then ⟨[34],[],false⟩ else ⟨[],[1298],false⟩) else (if n < 1299 then ⟨[1299],[],false⟩ else ⟨[175],[],false⟩))) else (if n < 1303 then (if n < 1301 then ⟨[1301],[],false⟩ else (if n < 1302 then ⟨[127,1302],[1303],false⟩ else ⟨[],[100,1442,1606],false⟩)) else (if n < 1305 then (if n < 1304 then ⟨[94,1304],[],false⟩ else ⟨[653,717,724,731,746,753,1006,1094,1114,1212,1219,1285,1337,1365,1430,1514,1601,1646,1693,1721,1755,1774,1781],[],false⟩) else (if n < 1306 then ⟨[1306],[],false⟩ else ⟨[25],[1307],false⟩)))) else (if n < 1314 then (if n < 1310 then (if n < 1308 then ⟨[16],[],false⟩ else (if n < 1309 then ⟨[],[1309],false⟩ else ⟨[1310],[],false⟩)) else (if n < 1312 then (if n < 1311 then ⟨[175],[],false⟩ else ⟨[1312],[],false⟩) else (if n < 1313 then ⟨[127,1313],[1314],false⟩ else ⟨[],[100,1442,1606],false⟩))) else (if n < 1318 then (if n < 1316 then (if n < 1315 then ⟨[94,1315],[],false⟩ else ⟨[653,717,724,731,746,753,1006,1094,1114,1212,1219,1285,1337,1365,1430,1514,1601,1646,1693,1721,1755,1774,1781],[],false⟩) else (if n < 1317 then ⟨[19,1317],[1318],false⟩ else ⟨[],[55,115,540,1210,1335],false⟩)) else (if n < 1320 then (if n < 1319 then ⟨[58],[],false⟩ else ⟨[1320],[],false⟩) else (if n < 1321 then ⟨[31,1321],[1322],false⟩ else ⟨[],[115,1335,1644],false⟩)))))) else (if n < 1351 then (if n < 1336 then (if n < 1329 then (if n < 1325 then (if n < 1323 then ⟨[226],[],false⟩ else (if n < 1324 then ⟨[],[1324],false⟩ else ⟨[1325],[],false⟩)) else (if n < 1327 then (if n < 1326 then ⟨[241],[],false⟩ else ⟨[1327],[],false⟩) else (if n < 1328 then ⟨[166,1328],[1329],false⟩ else ⟨[],[100,1261,1442],false⟩))) else (if n < 1332 then (if n < 1330 then ⟨[109,1330],[],false⟩ else (if n < 1331 then ⟨[717,724,731,746,753,760,963,1057,1094,1114,1142,1365,1430,1437,1514,1601,1693,1755],[],false⟩ else ⟨[1332],[],false⟩)) else (if n < 1334 then (if n < 1333 then ⟨[1333],[1334],false⟩ else ⟨[],[136,1342],false⟩) else (if n < 1335 then ⟨[13],[],false⟩ else ⟨[],[1336],false⟩)))) else (if n < 1343 then (if n < 1339 then (if n < 1337 then ⟨[1337],[],false⟩ else (if n < 1338 then ⟨[142],[],false⟩ else ⟨[1339],[],false⟩)) else (if n < 1341 then (if n < 1340 then ⟨[82,1340],[1341],false⟩ else ⟨[],[100,975],false⟩) else (if n < 1342 then ⟨[49],[],false⟩ else ⟨[],[1343],false⟩))) else (if n < 1347 then (if n < 1345 then (if n < 1344 then ⟨[1344],[],false⟩ else ⟨[175],[],false⟩) else (if n < 1346 then ⟨[1346],[],false⟩ else ⟨[127,1347],[1348],false⟩)) else (if n < 1349 then (if n < 1348 then ⟨[],[100,1442],false⟩ else ⟨[94,1349],[],false⟩) else (if n < 1350 then ⟨[717,724,731,746,753,760,1006,1057,1094,1114,1142,1212,1219,1285,1337,1365,1430,1437,1514,1601,1693,1721,1755,1781],[],false⟩ else ⟨[19,1351],[1352],false⟩))))) else (if n < 1365 then (if n < 1358 then (if n < 1354 then (if n < 1352 then ⟨[],[55,115,1210,1335],false⟩ else (if n < 1353 then ⟨[58],[],false⟩ else ⟨[1354],[],false⟩)) else (if n < 1356 then (if n < 1355 then ⟨[31,1355],[1356],false⟩ else ⟨[],[115,1335,1644],false⟩) else (if n < 1357 then ⟨[229],[],false⟩ else ⟨[43,1358],[1359],false⟩))) else (if n < 1361 then (if n < 1359 then ⟨[],[10,1457],false⟩ else (if n < 1360 then ⟨[70],[],false⟩ else ⟨[1361],[],false⟩)) else (if n < 1363 then (if n < 1362 then ⟨[85,1362],[1363],false⟩ else ⟨[],[268,502,715,722,729,744,751,758,1070,1092,1140,1428,1599,1779],false⟩) else (if n < 1364 then ⟨[190],[],false⟩ else ⟨[1365],[],false⟩)))) else (if n < 1372 then (if n < 1368 then (if n < 1366 then ⟨[1366],[1367],false⟩ else (if n < 1367 then ⟨[],[136,1726],false⟩ else ⟨[13],[],false⟩)) else (if n < 1370 then (if n < 1369 then ⟨[],[1369],false⟩ else ⟨[1370],[],false⟩) else (if n < 1371 then ⟨[241],[],false⟩ else ⟨[1372],[],false⟩))) else (if n < 1376 then (if n < 1374 then (if n < 1373 then ⟨[166,1373],[1374],false⟩ else ⟨[],[100,1261],false⟩) else (if n < 1375 then ⟨[109,1375],[],false⟩ else ⟨[717,724,731,746,753,760,963,1057,1094,1114,1142,1365,1430,1437,1514,1601,1693,1755],[],false⟩)) else (if n < 1378 then (if n < 1377 then ⟨[1377],[],false⟩ else ⟨[1378],[1379],false⟩) else (if n < 1379 then ⟨[],[136,1297],false⟩ else ⟨[13],[],false⟩))))))))) else (if n < 1610 then (if n < 1495 then (if n < 1437 then (if n < 1408 then (if n < 1394 then (if n < 1387 then (if n < 1383 then (if n < 1381 then ⟨[130,1381],[1382],false⟩ else (if n < 1382 then ⟨[],[10,851,858,938],false⟩ else ⟨[400],[],false⟩)) else (if n < 1385 then (if n < 1384 then ⟨[1384],[],false⟩ else ⟨[178,1385],[1386],false⟩) else (if n < 1386 then ⟨[],[115,1055],false⟩ else ⟨[64],[],false⟩))) else (if n < 1390 then (if n < 1388 then ⟨[],[1388],false⟩ else (if n < 1389 then ⟨[1389],[],false⟩ else ⟨[175],[],false⟩)) else (if n < 1392 then (if n < 1391 then ⟨[1391],[],false⟩ else ⟨[127,1392],[1393],false⟩) else (if n < 1393 then ⟨[],[100,1606],false⟩ else ⟨[94],[],false⟩)))) else (if n < 1401 then (if n < 1397 then (if n < 1395 then ⟨[],[1395],false⟩ else (if n < 1396 then ⟨[1396],[],false⟩ else ⟨[103],[],false⟩)) else (if n < 1399 then (if n < 1398 then ⟨[1398],[],false⟩ else ⟨[232,1399],[1400],false⟩) else (if n < 1400 then ⟨[],[100,540,1402],false⟩ else ⟨[34,1401],[],false⟩))) else (if n < 1404 then (if n < 1402 then ⟨[717,724,731,746,753,760,1094,1114,1142,1332,1365,1389,1418,1437,1514,1601,1608,1755],[],false⟩ else (if n < 1403 then ⟨[],[1403],false⟩ else ⟨[1404],[],false⟩)) else (if n < 1406 then (if n < 1405 then ⟨[46],[],false⟩ else ⟨[1406],[],false⟩) else (if n < 1407 then ⟨[52,1407],[1408],false⟩ else ⟨[],[100,115,268,502,715,722,729,744,751,758,1055,1092,1140,1512,1599,1606],false⟩))))) else (if n < 1422 then (if n < 1415 then (if n < 1411 then (if n < 1409 then ⟨[22,1409],[],false⟩ else (if n < 1410 then ⟨[717,724,731,746,753,760,1057,1094,1114,1142,1365,1430,1437,1514,1601,1755],[],false⟩ else ⟨[43,1411],[1412],false⟩)) else (if n < 1413 then (if n < 1412 then ⟨[],[10,130,540,1268,1381,1593,1629],false⟩ else ⟨[70],[],false⟩) else (if n < 1414 then ⟨[1414],[],false⟩ else ⟨[85,1415],[1416],false⟩))) else (if n < 1418 then (if n < 1416 then ⟨[],[115,268,502,715,722,729,744,751,758,1070,1092,1140,1335,1428,1435,1599,1779],false⟩ else (if n < 1417 then ⟨[190],[],false⟩ else ⟨[1418],[],false⟩)) else (if n < 1420 then (if n < 1419 then ⟨[1419],[1420],false⟩ else ⟨[],[235,908,1034,1041,1161,1323,1368,1421,1764],false⟩) else (if n < 1421 then ⟨[13],[],false⟩ else ⟨[],[1422],false⟩)))) else (if n < 1429 then (if n < 1425 then (if n < 1423 then ⟨[1423],[],false⟩ else (if n < 1424 then ⟨[241],[],false⟩ else ⟨[1425],[],false⟩)) else (if n < 1427 then (if n < 1426 then ⟨[166,1426],[1427],false⟩ else ⟨[],[100,1442],false⟩) else (if n < 1428 then ⟨[109],[],false⟩ else ⟨[],[1429],false⟩))) else (if n < 1433 then (if n < 1431 then (if n < 1430 then ⟨[1430],[],false⟩ else ⟨[352],[],false⟩) else (if n < 1432 then ⟨[1432],[],false⟩ else ⟨[163,1433],[1434],false⟩)) else (if n < 1435 then (if n < 1434 then ⟨[],[100,975],false⟩ else ⟨[160],[],false⟩) else (if n < 1436 then ⟨[],[1436],false⟩ else ⟨[1437],[],false⟩)))))) else (if n < 1466 then (if n < 1451 then (if n < 1444 then (if n < 1440 then (if n < 1438 then ⟨[355],[],false⟩ else (if n < 1439 then ⟨[1439],[],false⟩ else ⟨[163,1440],[1441],false⟩)) else (if n < 1442 then (if n < 1441 then ⟨[],[100,975],false⟩ else ⟨[160],[],false⟩) else (if n < 1443 then ⟨[],[1443],false⟩ else ⟨[1444],[],false⟩))) else (if n < 1447 then (if n < 1445 then ⟨[46],[],false⟩ else (if n < 1446 then ⟨[1446],[],false⟩ else ⟨[52,1447],[1448],false⟩)) else (if n < 1449 then (if n < 1448 then ⟨[],[100,115,268,502,715,722,729,744,751,758,1055,1092,1140,1512,1599,1606],false⟩ else ⟨[22],[],false⟩) else (if n < 1450 then ⟨[19,1450],[1451],false⟩ else ⟨[],[55,540,1394,1490,1541],false⟩)))) else (if n < 1458 then (if n < 1454 then (if n < 1452 then ⟨[58,1452],[],false⟩ else (if n < 1453 then ⟨[238],[],false⟩ else ⟨[1454],[],false⟩)) else (if n < 1456 then (if n < 1455 then ⟨[31,1455],[1456],false⟩ else ⟨[],[55,115,268,502,540,715,744,751,1004,1092,1210,1283,1335,1428,1599,1719,1779],false⟩) else (if n < 1457 then ⟨[61],[],false⟩ else ⟨[],[1458],false⟩))) else (if n < 1462 then (if n < 1460 then (if n < 1459 then ⟨[1459],[],false⟩ else ⟨[223],[],false⟩) else (if n < 1461 then ⟨[1461],[],false⟩ else ⟨[304,1462],[1463],false⟩)) else (if n < 1464 then (if n < 1463 then ⟨[],[100,1402],false⟩ else ⟨[16,1464],[],false⟩) else (if n < 1465 then ⟨[1389,1418],[],false⟩ else ⟨[1466],[],false⟩))))) else (if n < 1480 then (if n < 1473 then (if n < 1469 then (if n < 1467 then ⟨[1467],[1468],false⟩ else (if n < 1468 then ⟨[],[136,1387],false⟩ else ⟨[13],[],false⟩)) else (if n < 1471 then (if n < 1470 then ⟨[],[1470],false⟩ else ⟨[1471],[],false⟩) else (if n < 1472 then ⟨[445],[],false⟩ else ⟨[1473],[],false⟩))) else (if n < 1476 then (if n < 1474 then ⟨[184,1474],[1475],false⟩ else (if n < 1475 then ⟨[],[100,1261],false⟩ else ⟨[181],[],false⟩)) else (if n < 1478 then (if n < 1477 then ⟨[19,1477],[1478],false⟩ else ⟨[],[55,1210],false⟩) else (if n < 1479 then ⟨[58],[],false⟩ else ⟨[1480],[],false⟩)))) else (if n < 1487 then (if n < 1483 then (if n < 1481 then ⟨[31,1481],[1482],false⟩ else (if n < 1482 then ⟨[],[115,1644],false⟩ else ⟨[370],[],false⟩)) else (if n < 1485 then (if n < 1484 then ⟨[],[1484],false⟩ else ⟨[1485],[],false⟩) else (if n < 1486 then ⟨[103],[],false⟩ else ⟨[1487],[],false⟩))) else (if n < 1491 then (if n < 1489 then (if n < 1488 then ⟨[406,1488],[1489],false⟩ else ⟨[],[100,1402],false⟩) else (if n < 1490 then ⟨[34],[],false⟩ else ⟨[],[1491],false⟩)) else (if n < 1493 then (if n < 1492 then ⟨[1492],[],false⟩ else ⟨[103],[],false⟩) else (if n < 1494 then ⟨[1494],[],false⟩ else ⟨[298,1495],[1496],false⟩))))))) else (if n < 1552 then (if n < 1523 then (if n < 1509 then (if n < 1502 then (if n < 1498 then (if n < 1496 then ⟨[],[100,1402],false⟩ else (if n < 1497 then ⟨[34,1497],[],false⟩ else ⟨[1332,1608],[],false⟩)) else (if n < 1500 then (if n < 1499 then ⟨[43,1499],[1500],false⟩ else ⟨[],[10,19,115,130,540,1223,1268,1450,1614,1677,1793],false⟩) else (if n < 1501 then ⟨[70],[],false⟩ else ⟨[1502],[],false⟩))) else (if n < 1505 then (if n < 1503 then ⟨[85,1503],[1504],false⟩ else (if n < 1504 then ⟨[],[115,268,502,715,722,729,744,751,758,1092,1140,1335,1428,1435,1599],false⟩ else ⟨[190],[],false⟩)) else (if n < 1507 then (if n < 1506 then ⟨[148,1506],[1507],false⟩ else ⟨[],[55,872,1283,1483],false⟩) else (if n < 1508 then ⟨[205],[],false⟩ else ⟨[1509],[],false⟩)))) else (if n < 1516 then (if n < 1512 then (if n < 1510 then ⟨[187,1510],[1511],false⟩ else (if n < 1511 then ⟨[],[115,961,1512,1691],false⟩ else ⟨[343],[],false⟩)) else (if n < 1514 then (if n < 1513 then ⟨[],[1513],false⟩ else ⟨[1514],[],false⟩) else (if n < 1515 then ⟨[208],[],false⟩ else ⟨[1516],[],false⟩))) else (if n < 1519 then (if n < 1517 then ⟨[82,1517],[1518],false⟩ else (if n < 1518 then ⟨[],[100,975],false⟩ else ⟨[49],[],false⟩)) else (if n < 1521 then (if n < 1520 then ⟨[],[1520],false⟩ else ⟨[1521],[],false⟩) else (if n < 1522 then ⟨[103],[],false⟩ else ⟨[1523],[],false⟩))))) else (if n < 1537 then (if n < 1530 then (if n < 1526 then (if n < 1524 then ⟨[211,1524],[1525],false⟩ else (if n < 1525 then ⟨[],[100,1606],false⟩ else ⟨[34],[],false⟩)) else (if n < 1528 then (if n < 1527 then ⟨[19,1527],[1528],false⟩ else ⟨[],[55,115,268,540,651,1210,1335,1644,1772],false⟩) else (if n < 1529 then ⟨[58,1529],[],false⟩ else ⟨[238],[],false⟩))) else (if n < 1533 then (if n < 1531 then ⟨[1531],[],false⟩ else (if n < 1532 then ⟨[31,1532],[1533],false⟩ else ⟨[],[55,115,540,651,1210,1335,1644],false⟩)) else (if n < 1535 then (if n < 1534 then ⟨[388],[],false⟩ else ⟨[19,1535],[1536],false⟩) else (if n < 1536 then ⟨[],[55,115,1210,1335],false⟩ else ⟨[58],[],false⟩)))) else (if n < 1544 then (if n < 1540 then (if n < 1538 then ⟨[1538],[],false⟩ else (if n < 1539 then ⟨[31,1539],[1540],false⟩ else ⟨[],[115,1335],false⟩)) else (if n < 1542 then (if n < 1541 then ⟨[214],[],false⟩ else ⟨[],[1542],false⟩) else (if n < 1543 then ⟨[1543],[],false⟩ else ⟨[103],[],false⟩))) else (if n < 1548 then (if n < 1546 then (if n < 1545 then ⟨[1545],[],false⟩ else ⟨[442,1546],[1547],false⟩) else (if n < 1547 then ⟨[],[100,1402],false⟩ else ⟨[34,1548],[],false⟩)) else (if n < 1550 then (if n < 1549 then ⟨[1332,1608],[],false⟩ else ⟨[],[1550],false⟩) else (if n < 1551 then ⟨[1551],[],false⟩ else ⟨[103],[],false⟩)))))) else (if n < 1581 then (if n < 1566 then (if n < 1559 then (if n < 1555 then (if n < 1553 then ⟨[1553],[],false⟩ else (if n < 1554 then ⟨[217,1554],[1555],false⟩ else ⟨[],[100,1606],false⟩)) else (if n < 1557 then (if n < 1556 then ⟨[34],[],false⟩ else ⟨[19,1557],[1558],false⟩) else (if n < 1558 then ⟨[],[55,872,1283,1483],false⟩ else ⟨[58],[],false⟩))) else (if n < 1562 then (if n < 1560 then ⟨[1560],[],false⟩ else (if n < 1561 then ⟨[31,1561],[1562],false⟩ else ⟨[],[115,961,1512,1691],false⟩)) else (if n < 1564 then (if n < 1563 then ⟨[337],[],false⟩ else ⟨[148,1564],[1565],false⟩) else (if n < 1565 then ⟨[],[10,55,872,1283,1483,1584],false⟩ else ⟨[205],[],false⟩)))) else (if n < 1573 then (if n < 1569 then (if n < 1567 then ⟨[1567],[],false⟩ else (if n < 1568 then ⟨[187,1568],[1569],false⟩ else ⟨[],[115,268,502,715,722,729,744,751,758,961,1055,1092,1140,1435,1512,1599,1691],false⟩)) else (if n < 1571 then (if n < 1570 then ⟨[340],[],false⟩ else ⟨[43,1571],[1572],false⟩) else (if n < 1572 then ⟨[],[55,872,1283,1483],false⟩ else ⟨[70],[],false⟩))) else (if n < 1577 then (if n < 1575 then (if n < 1574 then ⟨[1574],[],false⟩ else ⟨[85,1575],[1576],false⟩) else (if n < 1576 then ⟨[],[115,961,1512,1691],false⟩ else ⟨[190],[],false⟩)) else (if n < 1579 then (if n < 1578 then ⟨[43,1578],[1579],false⟩ else ⟨[],[10,130,772,1381,1629],false⟩) else (if n < 1580 then ⟨[70],[],false⟩ else ⟨[1581],[],false⟩))))) else (if n < 1595 then (if n < 1588 then (if n < 1584 then (if n < 1582 then ⟨[85,1582],[1583],false⟩ else (if n < 1583 then ⟨[],[268,502,715,722,729,744,751,758,1070,1092,1140,1435,1599,1779],false⟩ else ⟨[190],[],false⟩)) else (if n < 1586 then (if n < 1585 then ⟨[],[1585],false⟩ else ⟨[1586],[],false⟩) else (if n < 1587 then ⟨[223],[],false⟩ else ⟨[1588],[],false⟩))) else (if n < 1591 then (if n < 1589 then ⟨[307,1589],[1590],false⟩ else (if n < 1590 then ⟨[],[100,629,1402],false⟩ else ⟨[16,1591],[],false⟩)) else (if n < 1593 then (if n < 1592 then ⟨[977,1332,1389,1404,1418,1608],[],false⟩ else ⟨[130,1593],[1594],false⟩) else (if n < 1594 then ⟨[],[10,28,540,597,851,858,938,1182],false⟩ else ⟨[325],[],false⟩)))) else (if n < 1602 then (if n < 1598 then (if n < 1596 then ⟨[1596],[],false⟩ else (if n < 1597 then ⟨[178,1597],[1598],false⟩ else ⟨[],[115,1055],false⟩)) else (if n < 1600 then (if n < 1599 then ⟨[64],[],false⟩ else ⟨[],[1600],false⟩) else (if n < 1601 then ⟨[1601],[],false⟩ else ⟨[358],[],false⟩))) else (if n < 1606 then (if n < 1604 then (if n < 1603 then ⟨[1603],[],false⟩ else ⟨[163,1604],[1605],false⟩) else (if n < 1605 then ⟨[],[100,975],false⟩ else ⟨[160],[],false⟩)) else (if n < 1608 then (if n < 1607 then ⟨[],[1607],false⟩ else ⟨[1608],[],false⟩) else (if n < 1609 then ⟨[46],[],false⟩ else ⟨[1610],[],false⟩)))))))) else (if n < 1725 then (if n < 1667 then (if n < 1638 then (if n < 1624 then (if n < 1617 then (if n < 1613 then (if n < 1611 then ⟨[52,1611],[1612],false⟩ else (if n < 1612 then ⟨[],[100,115,268,502,715,722,729,744,751,758,1004,1070,1092,1140,1335,1428,1435,1512,1599,1606,1719,1779],false⟩ else ⟨[22,1613],[],false⟩)) else (if n < 1615 then (if n < 1614 then ⟨[1344,1418,1728],[],false⟩ else ⟨[],[1615],false⟩) else (if n < 1616 then ⟨[1616],[],false⟩ else ⟨[223],[],false⟩))) else (if n < 1620 then (if n < 1618 then ⟨[1618],[],false⟩ else (if n < 1619 then ⟨[310,1619],[1620],false⟩ else ⟨[],[100,1402],false⟩)) else (if n < 1622 then (if n < 1621 then ⟨[16,1621],[],false⟩ else ⟨[1389,1418],[],false⟩) else (if n < 1623 then ⟨[148,1623],[1624],false⟩ else ⟨[],[55,1283],false⟩)))) else (if n < 1631 then (if n < 1627 then (if n < 1625 then ⟨[205],[],false⟩ else (if n < 1626 then ⟨[1626],[],false⟩ else ⟨[187,1627],[1628],false⟩)) else (if n < 1629 then (if n < 1628 then ⟨[],[115,1512],false⟩ else ⟨[334],[],false⟩) else (if n < 1630 then ⟨[],[1630],false⟩ else ⟨[1631],[],false⟩))) else (if n < 1634 then (if n < 1632 then ⟨[223],[],false⟩ else (if n < 1633 then ⟨[1633],[],false⟩ else ⟨[313,1634],[1635],false⟩)) else (if n < 1636 then (if n < 1635 then ⟨[],[100,1402],false⟩ else ⟨[16,1636],[],false⟩) else (if n < 1637 then ⟨[1389,1418],[],false⟩ else ⟨[319,1638],[1639],false⟩))))) else (if n < 1652 then (if n < 1645 then (if n < 1641 then (if n < 1639 then ⟨[],[10,28,540,597,851,858,938,945,1011,1062,1182,1189,1196],false⟩ else (if n < 1640 then ⟨[322],[],false⟩ else ⟨[1641],[],false⟩)) else (if n < 1643 then (if n < 1642 then ⟨[247,1642],[1643],false⟩ else ⟨[],[115,1055],false⟩) else (if n < 1644 then ⟨[244],[],false⟩ else ⟨[],[1645],false⟩))) else (if n < 1648 then (if n < 1646 then ⟨[1646],[],false⟩ else (if n < 1647 then ⟨[253],[],false⟩ else ⟨[1648],[],false⟩)) else (if n < 1650 then (if n < 1649 then ⟨[82,1649],[1650],false⟩ else ⟨[],[100,975],false⟩) else (if n < 1651 then ⟨[49],[],false⟩ else ⟨[148,1652],[1653],false⟩)))) else (if n < 1659 then (if n < 1655 then (if n < 1653 then ⟨[],[55,1283],false⟩ else (if n < 1654 then ⟨[205],[],false⟩ else ⟨[1655],[],false⟩)) else (if n < 1657 then (if n < 1656 then ⟨[187,1656],[1657],false⟩ else ⟨[],[115,1512],false⟩) else (if n < 1658 then ⟨[346],[],false⟩ else ⟨[148,1659],[1660],false⟩))) else (if n < 1663 then (if n < 1661 then (if n < 1660 then ⟨[],[55,1283],false⟩ else ⟨[205],[],false⟩) else (if n < 1662 then ⟨[1662],[],false⟩ else ⟨[187,1663],[1664],false⟩)) else (if n < 1665 then (if n < 1664 then ⟨[],[115,1512],false⟩ else ⟨[349],[],false⟩) else (if n < 1666 then ⟨[],[1666],false⟩ else ⟨[1667],[],false⟩)))))) else (if n < 1696 then (if n < 1681 then (if n < 1674 then (if n < 1670 then (if n < 1668 then ⟨[223],[],false⟩ else (if n < 1669 then ⟨[1669],[],false⟩ else ⟨[439,1670],[1671],false⟩)) else (if n < 1672 then (if n < 1671 then ⟨[],[100,629],false⟩ else ⟨[16,1672],[],false⟩) else (if n < 1673 then ⟨[977,1332,1404,1608],[],false⟩ else ⟨[1674],[],false⟩))) else (if n < 1677 then (if n < 1675 then ⟨[1675],[1676],false⟩ else (if n < 1676 then ⟨[],[382,665,780,788,1124,1168,1175,1203,1469],false⟩ else ⟨[13],[],false⟩)) else (if n < 1679 then (if n < 1678 then ⟨[],[1678],false⟩ else ⟨[1679],[],false⟩) else (if n < 1680 then ⟨[274],[],false⟩ else ⟨[1681],[],false⟩)))) else (if n < 1688 then (if n < 1684 then (if n < 1682 then ⟨[82,1682],[1683],false⟩ else (if n < 1683 then ⟨[],[100,975],false⟩ else ⟨[49],[],false⟩)) else (if n < 1686 then (if n < 1685 then ⟨[19,1685],[1686],false⟩ else ⟨[],[55,115,268,502,540,722,729,872,1210,1283,1335,1435,1483],false⟩) else (if n < 1687 then ⟨[58],[],false⟩ else ⟨[1688],[],false⟩))) else (if n < 1692 then (if n < 1690 then (if n < 1689 then ⟨[31,1689],[1690],false⟩ else ⟨[],[115,268,502,722,729,751,1004,1335,1428,1512,1691,1719],false⟩) else (if n < 1691 then ⟨[172],[],false⟩ else ⟨[],[1692],false⟩)) else (if n < 1694 then (if n < 1693 then ⟨[1693],[],false⟩ else ⟨[277],[],false⟩) else (if n < 1695 then ⟨[1695],[],false⟩ else ⟨[82,1696],[1697],false⟩))))) else (if n < 1710 then (if n < 1703 then (if n < 1699 then (if n < 1697 then ⟨[],[100,975],false⟩ else (if n < 1698 then ⟨[49],[],false⟩ else ⟨[19,1699],[1700],false⟩)) else (if n < 1701 then (if n < 1700 then ⟨[],[55,1283],false⟩ else ⟨[58],[],false⟩) else (if n < 1702 then ⟨[1702],[],false⟩ else ⟨[31,1703],[1704],false⟩))) else (if n < 1706 then (if n < 1704 then ⟨[],[115,1512,1691],false⟩ else (if n < 1705 then ⟨[280],[],false⟩ else ⟨[],[1706],false⟩)) else (if n < 1708 then (if n < 1707 then ⟨[1707],[],false⟩ else ⟨[103],[],false⟩) else (if n < 1709 then ⟨[1709],[],false⟩ else ⟨[283,1710],[1711],false⟩)))) else (if n < 1717 then (if n < 1713 then (if n < 1711 then ⟨[],[100,1606],false⟩ else (if n < 1712 then ⟨[34],[],false⟩ else ⟨[319,1713],[1714],false⟩)) else (if n < 1715 then (if n < 1714 then ⟨[],[10,28,55,319,490,581,589,605,613,621,638,851,886,1026,1100,1155,1182,1189,1196,1283,1638],false⟩ else ⟨[457],[],false⟩) else (if n < 1716 then ⟨[1716],[],false⟩ else ⟨[247,1717],[1718],false⟩))) else (if n < 1721 then (if n < 1719 then (if n < 1718 then ⟨[],[115,1055,1512],false⟩ else ⟨[244],[],false⟩) else (if n < 1720 then ⟨[],[1720],false⟩ else ⟨[1721],[],false⟩)) else (if n < 1723 then (if n < 1722 then ⟨[361],[],false⟩ else ⟨[1723],[],false⟩) else (if n < 1724 then ⟨[163,1724],[1725],false⟩ else ⟨[],[100,975],false⟩))))))) else (if n < 1783 then (if n < 1754 then (if n < 1739 then (if n < 1732 then (if n < 1728 then (if n < 1726 then ⟨[160],[],false⟩ else (if n < 1727 then ⟨[],[1727],false⟩ else ⟨[1728],[],false⟩)) else (if n < 1730 then (if n < 1729 then ⟨[175],[],false⟩ else ⟨[1730],[],false⟩) else (if n < 1731 then ⟨[127,1731],[1732],false⟩ else ⟨[],[100,1606],false⟩))) else (if n < 1735 then (if n < 1733 then ⟨[94],[],false⟩ else (if n < 1734 then ⟨[148,1734],[1735],false⟩ else ⟨[],[10,55,1283,1483,1584],false⟩)) else (if n < 1737 then (if n < 1736 then ⟨[205],[],false⟩ else ⟨[1737],[],false⟩) else (if n < 1738 then ⟨[187,1738],[1739],false⟩ else ⟨[],[115,268,502,715,722,729,744,751,758,1055,1092,1140,1428,1435,1512,1599],false⟩)))) else (if n < 1746 then (if n < 1742 then (if n < 1740 then ⟨[289],[],false⟩ else (if n < 1741 then ⟨[43,1741],[1742],false⟩ else ⟨[],[10,19,115,130,923,1223,1450,1614,1677,1793],false⟩)) else (if n < 1744 then (if n < 1743 then ⟨[70],[],false⟩ else ⟨[1744],[],false⟩) else (if n < 1745 then ⟨[85,1745],[1746],false⟩ else ⟨[],[268,502,715,722,729,744,751,758,1092,1140,1435,1599],false⟩))) else (if n < 1750 then (if n < 1748 then (if n < 1747 then ⟨[190],[],false⟩ else ⟨[43,1748],[1749],false⟩) else (if n < 1749 then ⟨[],[10,1457],false⟩ else ⟨[70],[],false⟩)) else (if n < 1752 then (if n < 1751 then ⟨[1751],[],false⟩ else ⟨[85,1752],[1753],false⟩) else (if n < 1753 then ⟨[],[502,715,722,729,744,751,758,1092,1140],false⟩ else ⟨[190],[],false⟩))))) else (if n < 1768 then (if n < 1761 then (if n < 1757 then (if n < 1755 then ⟨[1755],[],false⟩ else (if n < 1756 then ⟨[1756],[1757],false⟩ else ⟨[],[136,1801],false⟩)) else (if n < 1759 then (if n < 1758 then ⟨[13],[],false⟩ else ⟨[],[1759],false⟩) else (if n < 1760 then ⟨[1760],[],false⟩ else ⟨[328],[],false⟩))) else (if n < 1764 then (if n < 1762 then ⟨[1762],[],false⟩ else (if n < 1763 then ⟨[25],[1763],false⟩ else ⟨[37],[],false⟩)) else (if n < 1766 then (if n < 1765 then ⟨[],[1765],false⟩ else ⟨[1766],[],false⟩) else (if n < 1767 then ⟨[241],[],false⟩ else ⟨[1768],[],false⟩)))) else (if n < 1775 then (if n < 1771 then (if n < 1769 then ⟨[166,1769],[1770],false⟩ else (if n < 1770 then ⟨[],[100,1261,1442],false⟩ else ⟨[109,1771],[],false⟩)) else (if n < 1773 then (if n < 1772 then ⟨[717,724,731,746,753,760,963,1057,1094,1114,1142,1365,1430,1437,1514,1601,1693,1755],[],false⟩ else ⟨[],[1773],false⟩) else (if n < 1774 then ⟨[1774],[],false⟩ else ⟨[364],[],false⟩))) else (if n < 1779 then (if n < 1777 then (if n < 1776 then ⟨[1776],[],false⟩ else ⟨[163,1777],[1778],false⟩) else (if n < 1778 then ⟨[],[100,975],false⟩ else ⟨[160],[],false⟩)) else (if n < 1781 then (if n < 1780 then ⟨[],[1780],false⟩ else ⟨[1781],[],false⟩) else (if n < 1782 then ⟨[367],[],false⟩ else ⟨[1783],[],false⟩)))))) else (if n < 1812 then (if n < 1797 then (if n < 1790 then (if n < 1786 then (if n < 1784 then ⟨[163,1784],[1785],false⟩ else (if n < 1785 then ⟨[],[100,975],false⟩ else ⟨[160],[],false⟩)) else (if n < 1788 then (if n < 1787 then ⟨[148,1787],[1788],false⟩ else ⟨[],[55,1283],false⟩) else (if n < 1789 then ⟨[205],[],false⟩ else ⟨[1790],[],false⟩))) else (if n < 1793 then (if n < 1791 then ⟨[187,1791],[1792],false⟩ else (if n < 1792 then ⟨[],[115,961,1691],false⟩ else ⟨[451],[],false⟩)) else (if n < 1795 then (if n < 1794 then ⟨[],[1794],false⟩ else ⟨[1795],[],false⟩) else (if n < 1796 then ⟨[223],[],false⟩ else ⟨[1797],[],false⟩)))) else (if n < 1804 then (if n < 1800 then (if n < 1798 then ⟨[316,1798],[1799],false⟩ else (if n < 1799 then ⟨[],[100,1402],false⟩ else ⟨[16,1800],[],false⟩)) else (if n < 1802 then (if n < 1801 then ⟨[1389,1418],[],false⟩ else ⟨[],[1802],false⟩) else (if n < 1803 then ⟨[1803],[],false⟩ else ⟨[175],[],false⟩))) else (if n < 1808 then (if n < 1806 then (if n < 1805 then ⟨[1805],[],false⟩ else ⟨[127,1806],[1807],false⟩) else (if n < 1807 then ⟨[],[100,1606],false⟩ else ⟨[94],[],false⟩)) else (if n < 1810 then (if n < 1809 then ⟨[73,1809],[1810],false⟩ else ⟨[],[55,872,1283,1483],false⟩) else (if n < 1811 then ⟨[121],[],false⟩ else ⟨[1812],[],false⟩))))) else (if n < 1826 then (if n < 1819 then (if n < 1815 then (if n < 1813 then ⟨[295,1813],[1814],false⟩ else (if n < 1814 then ⟨[],[115,961,1512,1691],false⟩ else ⟨[289],[],false⟩)) else (if n < 1817 then (if n < 1816 then ⟨[148,1816],[1817],false⟩ else ⟨[],[55,1283],false⟩) else (if n < 1818 then ⟨[205],[],false⟩ else ⟨[1819],[],false⟩))) else (if n < 1822 then (if n < 1820 then ⟨[187,1820],[1821],false⟩ else (if n < 1821 then ⟨[],[115,961,1691],false⟩ else ⟨[454],[],false⟩)) else (if n < 1824 then (if n < 1823 then ⟨[],[1823],false⟩ else ⟨[1824],[],false⟩) else (if n < 1825 then ⟨[103],[],false⟩ else ⟨[1826],[],false⟩)))) else (if n < 1833 then (if n < 1829 then (if n < 1827 then ⟨[373,1827],[1828],false⟩ else (if n < 1828 then ⟨[],[100,1606],false⟩ else ⟨[34],[],false⟩)) else (if n < 1831 then (if n < 1830 then ⟨[],[1830],false⟩ else ⟨[1831],[],false⟩) else (if n < 1832 then ⟨[223],[],false⟩ else ⟨[1833],[],false⟩))) else (if n < 1837 then (if n < 1835 then (if n < 1834 then ⟨[463,1834],[1835],false⟩ else ⟨[],[100,629],false⟩) else (if n < 1836 then ⟨[16,1836],[],false⟩ else ⟨[1332,1404],[],false⟩)) else (if n < 1839 then (if n < 1838 then ⟨[1838],[],false⟩ else ⟨[1839],[1840],false⟩) else (if n < 1840 then ⟨[],[136,822],false⟩ else ⟨[13],[],false⟩))))))))))) else ⟨[],[],false⟩
def certPops (n : Nat) : List (Nat × Nat) := if n < 180 then (if n < 90 then (if n < 45 then (if n < 22 then (if n < 11 then (if n < 5 then (if n < 2 then (if n < 1 then [(8,0)] else [(3,0)]) else (if n < 3 then [(3,1)] else (if n < 4 then [(4,2),(4,25),(4,50),(4,67),(4,70),(4,72),(4,77),(4,94),(4,99),(4,124),(4,134),(4,135),(4,143),(4,145),(4,147)] else [(1,3),(1,9),(1,18),(1,33),(1,38),(1,45),(1,51),(1,78),(1,89),(1,127),(1,167)]))) else (if n < 8 then (if n < 6 then [(1,2),(1,25),(1,50),(1,67),(1,70),(1,72),(1,77),(1,94),(1,99),(1,124),(1,134),(1,135),(1,143),(1,145),(1,147)] else (if n < 7 then [(2,4),(2,5),(2,7),(2,11),(2,12),(2,16),(2,21),(2,31),(2,36),(2,53),(2,60),(2,63),(2,81),(2,131),(2,136)] else [(1,6),(1,14),(1,24),(1,43),(1,49),(1,106),(1,163)])) else (if n < 9 then [(3,2),(3,8)] else (if n < 10 then [(4,8),(4,100),(4,101),(4,102),(4,103),(4,104),(4,105),(4,139),(4,146),(4,154),(4,156),(4,160),(4,176),(4,177),(4,178)] else [(3,4),(3,5),(3,7),(3,11),(3,12),(3,16),(3,21),(3,31),(3,36),(3,53),(3,60),(3,63),(3,81),(3,131),(3,136)])))) else (if n < 16 then (if n < 13 then (if n < 12 then [(1,10),(1,17),(1,27),(1,28),(1,42),(1,54),(1,55),(1,59),(1,61),(1,62),(1,82),(1,98),(1,132),(1,137)] else [(1,8),(1,100),(1,101),(1,102),(1,103),(1,104),(1,105),(1,139),(1,146),(1,154),(1,156),(1,160),(1,176),(1,177),(1,178)]) else (if n < 14 then [(6,6),(6,14),(6,24),(6,43),(6,49),(6,106),(6,163)] else (if n < 15 then [(2,13),(2,26),(2,37),(2,44),(2,56),(2,65),(2,66),(2,87),(2,88),(2,128),(2,166)] else [(5,6),(5,14),(5,24),(5,43),(5,49),(5,106),(5,163)]))) else (if n < 19 then (if n < 17 then [(1,15),(1,34),(1,58),(1,74),(1,79),(1,80),(1,109),(1,148)] else (if n < 18 then [(3,6),(3,14),(3,24),(3,43),(3,49),(3,106),(3,163)] else [(4,10),(4,17),(4,27),(4,28),(4,42),(4,54),(4,55),(4,59),(4,61),(4,62),(4,82),(4,98),(4,132),(4,137)])) else (if n < 20 then [(0,4),(0,5),(0,7),(0,11),(0,12),(0,16),(0,21),(0,31),(0,36),(0,53),(0,60),(0,63),(0,81),(0,131),(0,136)] else (if n < 21 then [(1,4)] else [(1,19),(1,23),(1,40),(1,68)]))))) else (if n < 33 then (if n < 27 then (if n < 24 then (if n < 23 then [(1,20),(1,22)] else [(0,13),(0,26),(0,37),(0,44),(0,56),(0,65),(0,66),(0,87),(0,88),(0,128),(0,166)]) else (if n < 25 then [(2,22),(2,96),(2,111),(2,113),(2,114),(2,115),(2,116),(2,138),(2,140),(2,149),(2,150),(2,151),(2,155),(2,159),(2,171)] else (if n < 26 then [(3,10)] else [(6,10),(6,17),(6,27),(6,28),(6,42),(6,54),(6,55),(6,59),(6,61),(6,62),(6,82),(6,98),(6,132),(6,137)]))) else (if n < 30 then (if n < 28 then [(3,15),(3,34),(3,58),(3,74),(3,79),(3,80),(3,109),(3,148)] else (if n < 29 then [(3,13),(3,26),(3,37),(3,44),(3,56),(3,65),(3,66),(3,87),(3,88),(3,128),(3,166)] else [(7,25),(7,50),(7,67),(7,70),(7,72),(7,77),(7,94),(7,99),(7,124),(7,134),(7,135),(7,143),(7,145),(7,147)])) else (if n < 31 then [(7,10),(7,17),(7,27),(7,28),(7,42),(7,54),(7,55),(7,59),(7,61),(7,62),(7,82),(7,98),(7,132),(7,137)] else (if n < 32 then [(1,29),(1,30),(1,35),(1,41),(1,85),(1,95),(1,130),(1,168)] else [(7,30)])))) else (if n < 39 then (if n < 36 then (if n < 34 then [(4,6),(4,14),(4,24),(4,43),(4,49),(4,106),(4,163)] else (if n < 35 then [(5,10),(5,17),(5,27),(5,28),(5,42),(5,54),(5,55),(5,59),(5,61),(5,62),(5,82),(5,98),(5,132),(5,137)] else [(7,6),(7,14),(7,24),(7,43),(7,49),(7,106),(7,163)])) else (if n < 37 then [(1,32),(1,39),(1,46),(1,90),(1,141),(1,157),(1,158),(1,173)] else (if n < 38 then [(6,15),(6,34),(6,58),(6,74),(6,79),(6,80),(6,109),(6,148)] else [(4,15),(4,34),(4,58),(4,74),(4,79),(4,80),(4,109),(4,148)]))) else (if n < 42 then (if n < 40 then [(7,35)] else (if n < 41 then [(0,22),(0,96),(0,111),(0,113),(0,114),(0,115),(0,116),(0,138),(0,140),(0,149),(0,150),(0,151),(0,155),(0,159),(0,171)] else [(7,4),(7,5),(7,11),(7,12),(7,16)])) else (if n < 43 then [(3,29),(3,30),(3,35),(3,41),(3,85),(3,95),(3,130),(3,168)] else (if n < 44 then [(2,19),(2,23),(2,40),(2,68)] else [(6,29),(6,30),(6,35),(6,41),(6,85),(6,95),(6,130),(6,168)])))))) else (if n < 67 then (if n < 56 then (if n < 50 then (if n < 47 then (if n < 46 then [(4,29),(4,30),(4,35),(4,41),(4,85),(4,95),(4,130),(4,168)] else [(7,41)]) else (if n < 48 then [(5,34)] else (if n < 49 then [(5,15)] else [(2,20),(2,57),(2,64),(2,71),(2,75),(2,76),(2,86),(2,93),(2,97),(2,112),(2,123),(2,129),(2,142),(2,144),(2,162)]))) else (if n < 53 then (if n < 51 then [(3,28)] else (if n < 52 then [(4,4),(4,5),(4,11),(4,12),(4,16)] else [(7,46),(7,52)])) else (if n < 54 then [(1,47),(1,48),(1,69),(1,84),(1,91),(1,92),(1,153),(1,161)] else (if n < 55 then [(3,47),(3,48),(3,69),(3,84),(3,91),(3,92),(3,153),(3,161)] else [(3,32),(3,39),(3,46),(3,90),(3,141),(3,157),(3,158),(3,173)])))) else (if n < 61 then (if n < 58 then (if n < 57 then [(6,25),(6,50),(6,67),(6,70),(6,72),(6,77),(6,94),(6,99),(6,124),(6,134),(6,135),(6,143),(6,145),(6,147)] else [(1,7)]) else (if n < 59 then [(5,29),(5,30),(5,35),(5,41),(5,85),(5,95),(5,130),(5,168)] else (if n < 60 then [(3,19),(3,23),(3,40),(3,68)] else [(1,52),(1,110),(1,125),(1,126),(1,169),(1,174),(1,175),(1,179)]))) else (if n < 64 then (if n < 62 then [(3,52),(3,110),(3,125),(3,126),(3,169),(3,174),(3,175),(3,179)] else (if n < 63 then [(3,20),(3,57),(3,64),(3,71),(3,75),(3,76),(3,86),(3,93),(3,97),(3,112),(3,123),(3,129),(3,142),(3,144),(3,162)] else [(1,13),(1,26),(1,37),(1,44),(1,56),(1,65),(1,66),(1,87),(1,88),(1,128),(1,166)])) else (if n < 65 then [(1,11)] else (if n < 66 then [(6,4),(6,5),(6,11),(6,12),(6,16)] else [(6,32),(6,39),(6,46),(6,90),(6,141),(6,157),(6,158),(6,173)]))))) else (if n < 78 then (if n < 72 then (if n < 69 then (if n < 68 then [(3,17)] else [(0,20),(0,57),(0,64),(0,71),(0,75),(0,76),(0,86),(0,93),(0,97),(0,112),(0,123),(0,129),(0,142),(0,144),(0,162)]) else (if n < 70 then [(5,58)] else (if n < 71 then [(3,59)] else [(1,60)]))) else (if n < 75 then (if n < 73 then [(3,62)] else (if n < 74 then [(0,19)] else [(5,25),(5,50),(5,67),(5,70),(5,72),(5,77),(5,94),(5,99),(5,124),(5,134),(5,135),(5,143),(5,145),(5,147)])) else (if n < 76 then [(1,31)] else (if n < 77 then [(1,36)] else [(3,42)])))) else (if n < 84 then (if n < 81 then (if n < 79 then [(4,32),(4,39),(4,46),(4,90),(4,141),(4,157),(4,158),(4,173)] else (if n < 80 then [(5,4),(5,5),(5,11),(5,12),(5,16)] else [(5,32),(5,39),(5,46),(5,90),(5,141),(5,157),(5,158),(5,173)])) else (if n < 82 then [(1,73),(1,83),(1,108),(1,133)] else (if n < 83 then [(3,73),(3,83),(3,108),(3,133)] else [(0,23)]))) else (if n < 87 then (if n < 85 then [(5,74)] else (if n < 86 then [(7,15),(7,34),(7,58),(7,74),(7,79),(7,80),(7,109),(7,148)] else [(1,16)])) else (if n < 88 then [(6,8),(6,100),(6,101),(6,102),(6,103),(6,104),(6,105),(6,139),(6,146),(6,154),(6,156),(6,160),(6,176),(6,177),(6,178)] else (if n < 89 then [(6,47),(6,48),(6,69),(6,84),(6,91),(6,92),(6,153),(6,161)] else [(4,47),(4,48),(4,69),(4,84),(4,91),(4,92),(4,153),(4,161)]))))))) else (if n < 135 then (if n < 112 then (if n < 101 then (if n < 95 then (if n < 92 then (if n < 91 then [(7,29)] else [(5,79)]) else (if n < 93 then [(5,80)] else (if n < 94 then [(1,81)] else [(3,82)]))) else (if n < 98 then (if n < 96 then [(7,47),(7,48),(7,69),(7,84),(7,91),(7,92),(7,153),(7,161)] else (if n < 97 then [(1,86),(1,96)] else [(1,21)])) else (if n < 99 then [(3,22),(3,96),(3,111),(3,113),(3,114),(3,115),(3,116),(3,138),(3,140),(3,149),(3,150),(3,151),(3,155),(3,159),(3,171)] else (if n < 100 then [(3,55)] else [(3,25),(3,100)])))) else (if n < 106 then (if n < 103 then (if n < 102 then [(3,50),(3,101)] else [(3,67),(3,102)]) else (if n < 104 then [(3,70),(3,103)] else (if n < 105 then [(3,72),(3,104)] else [(3,94),(3,105)]))) else (if n < 109 then (if n < 107 then [(2,73),(2,83),(2,108),(2,133)] else (if n < 108 then [(0,73),(0,107)] else [(0,68)])) else (if n < 110 then [(5,8),(5,100),(5,101),(5,102),(5,103),(5,104),(5,105),(5,139),(5,146),(5,154),(5,156),(5,160),(5,176),(5,177),(5,178)] else (if n < 111 then [(7,32),(7,110)] else [(1,71),(1,111)]))))) else (if n < 123 then (if n < 117 then (if n < 114 then (if n < 113 then [(1,63)] else [(1,64),(1,113)]) else (if n < 115 then [(1,57),(1,114)] else (if n < 116 then [(1,75),(1,115)] else [(1,76),(1,116)]))) else (if n < 120 then (if n < 118 then [(5,47),(5,117)] else (if n < 119 then [(5,48),(5,118)] else [(5,69),(5,119)])) else (if n < 121 then [(5,84),(5,120)] else (if n < 122 then [(5,91),(5,121)] else [(5,92),(5,122)])))) else (if n < 129 then (if n < 126 then (if n < 124 then [(1,53)] else (if n < 125 then [(3,98)] else [(7,39),(7,125)])) else (if n < 127 then [(7,90),(7,126)] else (if n < 128 then [(4,52),(4,110),(4,125),(4,126),(4,169),(4,174),(4,175),(4,179)] else [(6,52),(6,110),(6,125),(6,126),(6,169),(6,174),(6,175),(6,179)]))) else (if n < 132 then (if n < 130 then [(1,5)] else (if n < 131 then [(7,8),(7,100),(7,101),(7,102),(7,103),(7,104),(7,105),(7,139),(7,146),(7,154),(7,156),(7,160),(7,176),(7,177),(7,178)] else [(1,107),(1,152),(1,165),(1,172)])) else (if n < 133 then [(3,107),(3,152),(3,165),(3,172)] else (if n < 134 then [(0,40)] else [(3,27)])))))) else (if n < 157 then (if n < 146 then (if n < 140 then (if n < 137 then (if n < 136 then [(3,54)] else [(1,117),(1,118),(1,119),(1,120),(1,121),(1,122),(1,164),(1,170)]) else (if n < 138 then [(3,117),(3,118),(3,119),(3,120),(3,121),(3,122),(3,164),(3,170)] else (if n < 139 then [(1,123),(1,138)] else [(3,124),(3,139)]))) else (if n < 143 then (if n < 141 then [(1,129),(1,140)] else (if n < 142 then [(7,130)] else [(1,131)])) else (if n < 144 then [(3,132)] else (if n < 145 then [(1,136)] else [(3,137)])))) else (if n < 151 then (if n < 148 then (if n < 147 then [(3,77),(3,146)] else [(3,61)]) else (if n < 149 then [(5,52),(5,110),(5,125),(5,126),(5,169),(5,174),(5,175),(5,179)] else (if n < 150 then [(1,112),(1,149)] else [(1,93),(1,150)]))) else (if n < 154 then (if n < 152 then [(1,97),(1,151)] else (if n < 153 then [(0,83),(0,152)] else [(5,109)])) else (if n < 155 then [(3,99),(3,154)] else (if n < 156 then [(1,142),(1,155)] else [(3,143),(3,156)]))))) else (if n < 168 then (if n < 162 then (if n < 159 then (if n < 158 then [(7,85)] else [(7,95)]) else (if n < 160 then [(1,144),(1,159)] else (if n < 161 then [(3,147),(3,160)] else [(5,148)]))) else (if n < 165 then (if n < 163 then [(1,12)] else (if n < 164 then [(2,107),(2,152),(2,165),(2,172)] else [(5,153),(5,164)])) else (if n < 166 then [(0,108),(0,165)] else (if n < 167 then [(6,117),(6,118),(6,119),(6,120),(6,121),(6,122),(6,164),(6,170)] else [(4,117),(4,118),(4,119),(4,120),(4,121),(4,122),(4,164),(4,170)])))) else (if n < 174 then (if n < 171 then (if n < 169 then [(7,117),(7,118),(7,119),(7,120),(7,121),(7,122),(7,164),(7,170)] else (if n < 170 then [(7,141),(7,169)] else [(5,161),(5,170)])) else (if n < 172 then [(1,162),(1,171)] else (if n < 173 then [(0,133),(0,172)] else [(7,168)]))) else (if n < 177 then (if n < 175 then [(7,157),(7,174)] else (if n < 176 then [(7,158),(7,175)] else [(3,134),(3,176)])) else (if n < 178 then [(3,135),(3,177)] else (if n < 179 then [(3,145),(3,178)] else [(7,173),(7,179)])))))))) else []
def certPushes (n : Nat) : Nat → Option Nat := if n < 180 then (if n < 90 then (if n < 45 then (if n < 22 then (if n < 11 then (if n < 5 then (if n < 2 then (if n < 1 then (fun f => ([none,none,none,some 1,none,none,none,none])[f]?.join) else (fun f => ([none,none,none,some 2,none,none,none,none])[f]?.join)) else (if n < 3 then (fun f => ([none,some 5,none,some 8,some 3,none,none,none])[f]?.join) else (if n < 4 then (fun f => ([none,some 4,none,none,none,none,none,none])[f]?.join) else (fun f => ([some 19,some 20,some 6,some 10,some 51,some 79,some 65,some 41])[f]?.join)))) else (if n < 8 then (if n < 6 then (fun f => ([some 19,some 129,some 6,some 10,some 51,some 79,some 65,some 41])[f]?.join) else (if n < 7 then (fun f => ([none,some 7,none,some 17,some 33,some 15,some 13,some 35])[f]?.join) else (fun f => ([some 19,some 57,some 6,some 10,none,none,none,none])[f]?.join))) else (if n < 9 then (fun f => ([none,some 12,none,some 8,some 9,some 109,some 87,some 130])[f]?.join) else (if n < 10 then (fun f => ([none,some 4,none,none,none,none,none,none])[f]?.join) else (fun f => ([none,some 11,none,some 25,some 18,some 34,some 26,some 30])[f]?.join))))) else (if n < 16 then (if n < 13 then (if n < 12 then (fun f => ([some 19,some 64,some 6,some 10,some 51,some 79,some 65,some 41])[f]?.join) else (fun f => ([some 19,some 162,some 6,some 10,some 51,some 79,some 65,some 41])[f]?.join)) else (if n < 14 then (fun f => ([some 23,some 63,some 14,some 28,none,none,none,none])[f]?.join) else (if n < 15 then (fun f => ([none,some 7,none,some 17,some 33,some 15,some 13,some 35])[f]?.join) else (fun f => ([none,some 16,none,some 27,some 38,some 48,some 37,some 85])[f]?.join)))) else (if n < 19 then (if n < 17 then (fun f => ([some 19,some 86,some 6,some 10,some 51,some 79,some 65,some 41])[f]?.join) else (if n < 18 then (fun f => ([none,some 11,none,some 67,some 18,some 34,some 26,some 30])[f]?.join) else (fun f => ([none,some 4,none,none,none,none,none,none])[f]?.join))) else (if n < 20 then (fun f => ([some 73,some 21,some 43,some 59,none,none,none,none])[f]?.join) else (if n < 21 then (fun f => ([some 68,some 22,some 49,some 62,none,none,none,none])[f]?.join) else (fun f => ([some 19,some 97,some 6,some 10,none,none,none,none])[f]?.join)))))) else (if n < 33 then (if n < 27 then (if n < 24 then (if n < 23 then (fun f => ([some 40,some 22,some 24,some 98,none,none,none,none])[f]?.join) else (fun f => ([some 83,some 21,some 43,some 59,none,none,none,none])[f]?.join)) else (if n < 25 then (fun f => ([none,some 7,none,some 17,some 33,some 15,some 13,some 35])[f]?.join) else (if n < 26 then (fun f => ([none,some 5,none,some 100,some 3,some 74,some 56,some 29])[f]?.join) else (fun f => ([some 23,some 63,some 14,some 28,none,none,none,none])[f]?.join)))) else (if n < 30 then (if n < 28 then (fun f => ([none,some 11,none,some 134,some 18,some 34,some 26,some 30])[f]?.join) else (if n < 29 then (fun f => ([none,some 11,none,some 50,some 18,some 34,some 26,some 30])[f]?.join) else (fun f => ([none,some 31,none,some 42,some 45,some 58,some 44,some 90])[f]?.join))) else (if n < 31 then (fun f => ([none,some 31,none,some 42,some 45,some 58,some 44,some 32])[f]?.join) else (if n < 32 then (fun f => ([some 19,some 75,some 6,some 10,none,none,none,none])[f]?.join) else (fun f => ([none,some 36,none,some 55,some 78,some 80,some 66,some 110])[f]?.join))))) else (if n < 39 then (if n < 36 then (if n < 34 then (fun f => ([none,some 4,none,none,none,none,none,none])[f]?.join) else (if n < 35 then (fun f => ([none,some 16,none,some 27,some 38,some 47,some 37,some 85])[f]?.join) else (fun f => ([none,some 31,none,some 42,some 45,some 58,some 44,some 39])[f]?.join))) else (if n < 37 then (fun f => ([some 19,some 76,some 6,some 10,none,none,none,none])[f]?.join) else (if n < 38 then (fun f => ([some 23,some 63,some 14,some 28,none,none,none,none])[f]?.join) else (fun f => ([none,some 4,none,none,none,none,none,none])[f]?.join)))) else (if n < 42 then (if n < 40 then (fun f => ([none,some 36,none,some 55,some 78,some 80,some 66,some 125])[f]?.join) else (if n < 41 then (fun f => ([some 133,some 21,some 43,some 59,none,none,none,none])[f]?.join) else (fun f => ([none,some 31,none,some 42,some 45,some 58,some 44,some 46])[f]?.join))) else (if n < 43 then (fun f => ([none,some 11,none,some 77,some 18,some 34,some 26,some 30])[f]?.join) else (if n < 44 then (fun f => ([none,some 7,none,some 17,some 33,some 15,some 13,some 35])[f]?.join) else (fun f => ([some 23,some 63,some 14,some 28,none,none,none,none])[f]?.join))))))) else (if n < 67 then (if n < 56 then (if n < 50 then (if n < 47 then (if n < 46 then (fun f => ([none,some 4,none,none,none,none,none,none])[f]?.join) else (fun f => ([none,some 36,none,some 55,some 78,some 80,some 66,some 52])[f]?.join)) else (if n < 48 then (fun f => ([none,some 53,none,some 54,some 89,some 117,some 88,some 95])[f]?.join) else (if n < 49 then (fun f => ([none,some 53,none,some 54,some 89,some 118,some 88,some 95])[f]?.join) else (fun f => ([none,some 7,none,some 17,some 33,some 15,some 13,some 35])[f]?.join)))) else (if n < 53 then (if n < 51 then (fun f => ([none,some 5,none,some 101,some 3,some 74,some 56,some 29])[f]?.join) else (if n < 52 then (fun f => ([none,some 4,none,none,none,none,none,none])[f]?.join) else (fun f => ([none,some 60,none,some 61,some 127,some 148,some 128,some 52])[f]?.join))) else (if n < 54 then (fun f => ([some 19,some 123,some 6,some 10,none,none,none,none])[f]?.join) else (if n < 55 then (fun f => ([none,some 11,none,some 135,some 18,some 34,some 26,some 30])[f]?.join) else (fun f => ([none,some 11,none,some 99,some 18,some 34,some 26,some 30])[f]?.join))))) else (if n < 61 then (if n < 58 then (if n < 57 then (fun f => ([some 23,some 63,some 14,some 28,none,none,none,none])[f]?.join) else (fun f => ([some 68,some 114,some 49,some 62,none,none,none,none])[f]?.join)) else (if n < 59 then (fun f => ([none,some 16,none,some 27,some 38,some 69,some 37,some 85])[f]?.join) else (if n < 60 then (fun f => ([none,some 11,none,some 70,some 18,some 34,some 26,some 30])[f]?.join) else (fun f => ([some 19,some 71,some 6,some 10,none,none,none,none])[f]?.join)))) else (if n < 64 then (if n < 62 then (fun f => ([none,some 11,none,some 147,some 18,some 34,some 26,some 30])[f]?.join) else (if n < 63 then (fun f => ([none,some 11,none,some 72,some 18,some 34,some 26,some 30])[f]?.join) else (fun f => ([some 19,some 112,some 6,some 10,none,none,none,none])[f]?.join))) else (if n < 65 then (fun f => ([some 68,some 113,some 49,some 62,none,none,none,none])[f]?.join) else (if n < 66 then (fun f => ([some 23,some 63,some 14,some 28,none,none,none,none])[f]?.join) else (fun f => ([some 23,some 63,some 14,some 28,none,none,none,none])[f]?.join)))))) else (if n < 78 then (if n < 72 then (if n < 69 then (if n < 68 then (fun f => ([none,some 5,none,some 102,some 3,some 74,some 56,some 29])[f]?.join) else (fun f => ([some 108,some 21,some 43,some 59,none,none,none,none])[f]?.join)) else (if n < 70 then (fun f => ([none,some 53,none,some 54,some 89,some 119,some 88,some 95])[f]?.join) else (if n < 71 then (fun f => ([none,some 5,none,some 103,some 3,some 74,some 56,some 29])[f]?.join) else (fun f => ([some 68,some 111,some 49,some 62,none,none,none,none])[f]?.join)))) else (if n < 75 then (if n < 73 then (fun f => ([none,some 5,none,some 104,some 3,some 74,some 56,some 29])[f]?.join) else (if n < 74 then (fun f => ([some 107,some 81,some 106,some 82,none,none,none,none])[f]?.join) else (fun f => ([none,some 16,none,some 27,some 38,some 84,some 37,some 85])[f]?.join))) else (if n < 76 then (fun f => ([some 68,some 115,some 49,some 62,none,none,none,none])[f]?.join) else (if n < 77 then (fun f => ([some 68,some 116,some 49,some 62,none,none,none,none])[f]?.join) else (fun f => ([none,some 5,none,some 146,some 3,some 74,some 56,some 29])[f]?.join))))) else (if n < 84 then (if n < 81 then (if n < 79 then (fun f => ([none,some 4,none,none,none,none,none,none])[f]?.join) else (if n < 80 then (fun f => ([none,some 16,none,some 27,some 38,some 91,some 37,some 85])[f]?.join) else (fun f => ([none,some 16,none,some 27,some 38,some 92,some 37,some 85])[f]?.join))) else (if n < 82 then (fun f => ([some 19,some 93,some 6,some 10,none,none,none,none])[f]?.join) else (if n < 83 then (fun f => ([none,some 11,none,some 94,some 18,some 34,some 26,some 30])[f]?.join) else (fun f => ([some 152,some 81,some 106,some 82,none,none,none,none])[f]?.join)))) else (if n < 87 then (if n < 85 then (fun f => ([none,some 53,none,some 54,some 89,some 120,some 88,some 95])[f]?.join) else (if n < 86 then (fun f => ([none,some 31,none,some 42,some 45,some 58,some 44,some 157])[f]?.join) else (fun f => ([some 68,some 96,some 49,some 62,none,none,none,none])[f]?.join))) else (if n < 88 then (fun f => ([some 23,some 63,some 14,some 28,none,none,none,none])[f]?.join) else (if n < 89 then (fun f => ([some 23,some 63,some 14,some 28,none,none,none,none])[f]?.join) else (fun f => ([none,some 4,none,none,none,none,none,none])[f]?.join)))))))) else (if n < 135 then (if n < 112 then (if n < 101 then (if n < 95 then (if n < 92 then (if n < 91 then (fun f => ([none,some 36,none,some 55,some 78,some 80,some 66,some 126])[f]?.join) else (fun f => ([none,some 53,none,some 54,some 89,some 121,some 88,some 95])[f]?.join)) else (if n < 93 then (fun f => ([none,some 53,none,some 54,some 89,some 122,some 88,some 95])[f]?.join) else (if n < 94 then (fun f => ([some 68,some 150,some 49,some 62,none,none,none,none])[f]?.join) else (fun f => ([none,some 5,none,some 105,some 3,some 74,some 56,some 29])[f]?.join)))) else (if n < 98 then (if n < 96 then (fun f => ([none,some 31,none,some 42,some 45,some 58,some 44,some 158])[f]?.join) else (if n < 97 then (fun f => ([some 40,some 96,some 24,some 98,none,none,none,none])[f]?.join) else (fun f => ([some 68,some 151,some 49,some 62,none,none,none,none])[f]?.join))) else (if n < 99 then (fun f => ([none,some 11,none,some 124,some 18,some 34,some 26,some 30])[f]?.join) else (if n < 100 then (fun f => ([none,some 5,none,some 154,some 3,some 74,some 56,some 29])[f]?.join) else (fun f => ([none,some 12,none,some 100,some 9,some 109,some 87,some 130])[f]?.join))))) else (if n < 106 then (if n < 103 then (if n < 102 then (fun f => ([none,some 12,none,some 101,some 9,some 109,some 87,some 130])[f]?.join) else (fun f => ([none,some 12,none,some 102,some 9,some 109,some 87,some 130])[f]?.join)) else (if n < 104 then (fun f => ([none,some 12,none,some 103,some 9,some 109,some 87,some 130])[f]?.join) else (if n < 105 then (fun f => ([none,some 12,none,some 104,some 9,some 109,some 87,some 130])[f]?.join) else (fun f => ([none,some 12,none,some 105,some 9,some 109,some 87,some 130])[f]?.join)))) else (if n < 109 then (if n < 107 then (fun f => ([none,some 7,none,some 17,some 33,some 15,some 13,some 35])[f]?.join) else (if n < 108 then (fun f => ([some 107,some 131,some 163,some 132,none,none,none,none])[f]?.join) else (fun f => ([some 165,some 81,some 106,some 82,none,none,none,none])[f]?.join))) else (if n < 110 then (fun f => ([none,some 16,none,some 27,some 38,some 153,some 37,some 85])[f]?.join) else (if n < 111 then (fun f => ([none,some 60,none,some 61,some 127,some 148,some 128,some 110])[f]?.join) else (fun f => ([some 40,some 111,some 24,some 98,none,none,none,none])[f]?.join)))))) else (if n < 123 then (if n < 117 then (if n < 114 then (if n < 113 then (fun f => ([some 68,some 149,some 49,some 62,none,none,none,none])[f]?.join) else (fun f => ([some 40,some 113,some 24,some 98,none,none,none,none])[f]?.join)) else (if n < 115 then (fun f => ([some 40,some 114,some 24,some 98,none,none,none,none])[f]?.join) else (if n < 116 then (fun f => ([some 40,some 115,some 24,some 98,none,none,none,none])[f]?.join) else (fun f => ([some 40,some 116,some 24,some 98,none,none,none,none])[f]?.join)))) else (if n < 120 then (if n < 118 then (fun f => ([none,some 136,none,some 137,some 167,some 117,some 166,some 168])[f]?.join) else (if n < 119 then (fun f => ([none,some 136,none,some 137,some 167,some 118,some 166,some 168])[f]?.join) else (fun f => ([none,some 136,none,some 137,some 167,some 119,some 166,some 168])[f]?.join))) else (if n < 121 then (fun f => ([none,some 136,none,some 137,some 167,some 120,some 166,some 168])[f]?.join) else (if n < 122 then (fun f => ([none,some 136,none,some 137,some 167,some 121,some 166,some 168])[f]?.join) else (fun f => ([none,some 136,none,some 137,some 167,some 122,some 166,some 168])[f]?.join))))) else (if n < 129 then (if n < 126 then (if n < 124 then (fun f => ([some 68,some 138,some 49,some 62,none,none,none,none])[f]?.join) else (if n < 125 then (fun f => ([none,some 5,none,some 139,some 3,some 74,some 56,some 29])[f]?.join) else (fun f => ([none,some 60,none,some 61,some 127,some 148,some 128,some 125])[f]?.join))) else (if n < 127 then (fun f => ([none,some 60,none,some 61,some 127,some 148,some 128,some 126])[f]?.join) else (if n < 128 then (fun f => ([none,some 4,none,none,none,none,none,none])[f]?.join) else (fun f => ([some 23,some 63,some 14,some 28,none,none,none,none])[f]?.join)))) else (if n < 132 then (if n < 130 then (fun f => ([some 68,some 140,some 49,some 62,none,none,none,none])[f]?.join) else (if n < 131 then (fun f => ([none,some 31,none,some 42,some 45,some 58,some 44,some 141])[f]?.join) else (fun f => ([some 19,some 142,some 6,some 10,none,none,none,none])[f]?.join))) else (if n < 133 then (fun f => ([none,some 11,none,some 143,some 18,some 34,some 26,some 30])[f]?.join) else (if n < 134 then (fun f => ([some 172,some 81,some 106,some 82,none,none,none,none])[f]?.join) else (fun f => ([none,some 5,none,some 176,some 3,some 74,some 56,some 29])[f]?.join))))))) else (if n < 157 then (if n < 146 then (if n < 140 then (if n < 137 then (if n < 136 then (fun f => ([none,some 5,none,some 177,some 3,some 74,some 56,some 29])[f]?.join) else (fun f => ([some 19,some 144,some 6,some 10,none,none,none,none])[f]?.join)) else (if n < 138 then (fun f => ([none,some 11,none,some 145,some 18,some 34,some 26,some 30])[f]?.join) else (if n < 139 then (fun f => ([some 40,some 138,some 24,some 98,none,none,none,none])[f]?.join) else (fun f => ([none,some 12,none,some 139,some 9,some 109,some 87,some 130])[f]?.join)))) else (if n < 143 then (if n < 141 then (fun f => ([some 40,some 140,some 24,some 98,none,none,none,none])[f]?.join) else (if n < 142 then (fun f => ([none,some 36,none,some 55,some 78,some 80,some 66,some 169])[f]?.join) else (fun f => ([some 68,some 155,some 49,some 62,none,none,none,none])[f]?.join))) else (if n < 144 then (fun f => ([none,some 5,none,some 156,some 3,some 74,some 56,some 29])[f]?.join) else (if n < 145 then (fun f => ([some 68,some 159,some 49,some 62,none,none,none,none])[f]?.join) else (fun f => ([none,some 5,none,some 178,some 3,some 74,some 56,some 29])[f]?.join))))) else (if n < 151 then (if n < 148 then (if n < 147 then (fun f => ([none,some 12,none,some 146,some 9,some 109,some 87,some 130])[f]?.join) else (fun f => ([none,some 5,none,some 160,some 3,some 74,some 56,some 29])[f]?.join)) else (if n < 149 then (fun f => ([none,some 16,none,some 27,some 38,some 161,some 37,some 85])[f]?.join) else (if n < 150 then (fun f => ([some 40,some 149,some 24,some 98,none,none,none,none])[f]?.join) else (fun f => ([some 40,some 150,some 24,some 98,none,none,none,none])[f]?.join)))) else (if n < 154 then (if n < 152 then (fun f => ([some 40,some 151,some 24,some 98,none,none,none,none])[f]?.join) else (if n < 153 then (fun f => ([some 152,some 131,some 163,some 132,none,none,none,none])[f]?.join) else (fun f => ([none,some 53,none,some 54,some 89,some 164,some 88,some 95])[f]?.join))) else (if n < 155 then (fun f => ([none,some 12,none,some 154,some 9,some 109,some 87,some 130])[f]?.join) else (if n < 156 then (fun f => ([some 40,some 155,some 24,some 98,none,none,none,none])[f]?.join) else (fun f => ([none,some 12,none,some 156,some 9,some 109,some 87,some 130])[f]?.join)))))) else (if n < 168 then (if n < 162 then (if n < 159 then (if n < 158 then (fun f => ([none,some 36,none,some 55,some 78,some 80,some 66,some 174])[f]?.join) else (fun f => ([none,some 36,none,some 55,some 78,some 80,some 66,some 175])[f]?.join)) else (if n < 160 then (fun f => ([some 40,some 159,some 24,some 98,none,none,none,none])[f]?.join) else (if n < 161 then (fun f => ([none,some 12,none,some 160,some 9,some 109,some 87,some 130])[f]?.join) else (fun f => ([none,some 53,none,some 54,some 89,some 170,some 88,some 95])[f]?.join)))) else (if n < 165 then (if n < 163 then (fun f => ([some 68,some 171,some 49,some 62,none,none,none,none])[f]?.join) else (if n < 164 then (fun f => ([none,some 7,none,some 17,some 33,some 15,some 13,some 35])[f]?.join) else (fun f => ([none,some 136,none,some 137,some 167,some 164,some 166,some 168])[f]?.join))) else (if n < 166 then (fun f => ([some 165,some 131,some 163,some 132,none,none,none,none])[f]?.join) else (if n < 167 then (fun f => ([some 23,some 63,some 14,some 28,none,none,none,none])[f]?.join) else (fun f => ([none,some 4,none,none,none,none,none,none])[f]?.join))))) else (if n < 174 then (if n < 171 then (if n < 169 then (fun f => ([none,some 31,none,some 42,some 45,some 58,some 44,some 173])[f]?.join) else (if n < 170 then (fun f => ([none,some 60,none,some 61,some 127,some 148,some 128,some 169])[f]?.join) else (fun f => ([none,some 136,none,some 137,some 167,some 170,some 166,some 168])[f]?.join))) else (if n < 172 then (fun f => ([some 40,some 171,some 24,some 98,none,none,none,none])[f]?.join) else (if n < 173 then (fun f => ([some 172,some 131,some 163,some 132,none,none,none,none])[f]?.join) else (fun f => ([none,some 36,none,some 55,some 78,some 80,some 66,some 179])[f]?.join)))) else (if n < 177 then (if n < 175 then (fun f => ([none,some 60,none,some 61,some 127,some 148,some 128,some 174])[f]?.join) else (if n < 176 then (fun f => ([none,some 60,none,some 61,some 127,some 148,some 128,some 175])[f]?.join) else (fun f => ([none,some 12,none,some 176,some 9,some 109,some 87,some 130])[f]?.join))) else (if n < 178 then (fun f => ([none,some 12,none,some 177,some 9,some 109,some 87,some 130])[f]?.join) else (if n < 179 then (fun f => ([none,some 12,none,some 178,some 9,some 109,some 87,some 130])[f]?.join) else (fun f => ([none,some 60,none,some 61,some 127,some 148,some 128,some 179])[f]?.join))))))))) else fun _ => none
def cert : Cert := ⟨certNfa,certPops,certPushes,180,540⟩
theorem blankOK : term cert cert.blank = true := by decide +kernel
theorem initOK : acceptB cert 0 [true,false,false,false,true] = true := by decide +kernel
theorem popEndOK : (8,0) ∈ pop cert 0 := by decide +kernel
theorem descSize : cert.size = 180 := rfl
theorem check0 : checkDesc cert 0 = true := by decide +kernel
theorem check1 : checkDesc cert 1 = true := by decide +kernel
theorem check2 : checkDesc cert 2 = true := by decide +kernel
theorem check3 : checkDesc cert 3 = true := by decide +kernel
theorem check4 : checkDesc cert 4 = true := by decide +kernel
theorem check5 : checkDesc cert 5 = true := by decide +kernel
theorem check6 : checkDesc cert 6 = true := by decide +kernel
theorem check7 : checkDesc cert 7 = true := by decide +kernel
theorem check8 : checkDesc cert 8 = true := by decide +kernel
theorem check9 : checkDesc cert 9 = true := by decide +kernel
theorem check10 : checkDesc cert 10 = true := by decide +kernel
theorem check11 : checkDesc cert 11 = true := by decide +kernel
theorem check12 : checkDesc cert 12 = true := by decide +kernel
theorem check13 : checkDesc cert 13 = true := by decide +kernel
theorem check14 : checkDesc cert 14 = true := by decide +kernel
theorem check15 : checkDesc cert 15 = true := by decide +kernel
theorem check16 : checkDesc cert 16 = true := by decide +kernel
theorem check17 : checkDesc cert 17 = true := by decide +kernel
theorem check18 : checkDesc cert 18 = true := by decide +kernel
theorem check19 : checkDesc cert 19 = true := by decide +kernel
theorem check20 : checkDesc cert 20 = true := by decide +kernel
theorem check21 : checkDesc cert 21 = true := by decide +kernel
theorem check22 : checkDesc cert 22 = true := by decide +kernel
theorem check23 : checkDesc cert 23 = true := by decide +kernel
theorem check24 : checkDesc cert 24 = true := by decide +kernel
theorem check25 : checkDesc cert 25 = true := by decide +kernel
theorem check26 : checkDesc cert 26 = true := by decide +kernel
theorem check27 : checkDesc cert 27 = true := by decide +kernel
theorem check28 : checkDesc cert 28 = true := by decide +kernel
theorem check29 : checkDesc cert 29 = true := by decide +kernel
theorem check30 : checkDesc cert 30 = true := by decide +kernel
theorem check31 : checkDesc cert 31 = true := by decide +kernel
theorem check32 : checkDesc cert 32 = true := by decide +kernel
theorem check33 : checkDesc cert 33 = true := by decide +kernel
theorem check34 : checkDesc cert 34 = true := by decide +kernel
theorem check35 : checkDesc cert 35 = true := by decide +kernel
theorem check36 : checkDesc cert 36 = true := by decide +kernel
theorem check37 : checkDesc cert 37 = true := by decide +kernel
theorem check38 : checkDesc cert 38 = true := by decide +kernel
theorem check39 : checkDesc cert 39 = true := by decide +kernel
theorem check40 : checkDesc cert 40 = true := by decide +kernel
theorem check41 : checkDesc cert 41 = true := by decide +kernel
theorem check42 : checkDesc cert 42 = true := by decide +kernel
theorem check43 : checkDesc cert 43 = true := by decide +kernel
theorem check44 : checkDesc cert 44 = true := by decide +kernel
theorem check45 : checkDesc cert 45 = true := by decide +kernel
theorem check46 : checkDesc cert 46 = true := by decide +kernel
theorem check47 : checkDesc cert 47 = true := by decide +kernel
theorem check48 : checkDesc cert 48 = true := by decide +kernel
theorem check49 : checkDesc cert 49 = true := by decide +kernel
theorem check50 : checkDesc cert 50 = true := by decide +kernel
theorem check51 : checkDesc cert 51 = true := by decide +kernel
theorem check52 : checkDesc cert 52 = true := by decide +kernel
theorem check53 : checkDesc cert 53 = true := by decide +kernel
theorem check54 : checkDesc cert 54 = true := by decide +kernel
theorem check55 : checkDesc cert 55 = true := by decide +kernel
theorem check56 : checkDesc cert 56 = true := by decide +kernel
theorem check57 : checkDesc cert 57 = true := by decide +kernel
theorem check58 : checkDesc cert 58 = true := by decide +kernel
theorem check59 : checkDesc cert 59 = true := by decide +kernel
theorem check60 : checkDesc cert 60 = true := by decide +kernel
theorem check61 : checkDesc cert 61 = true := by decide +kernel
theorem check62 : checkDesc cert 62 = true := by decide +kernel
theorem check63 : checkDesc cert 63 = true := by decide +kernel
theorem check64 : checkDesc cert 64 = true := by decide +kernel
theorem check65 : checkDesc cert 65 = true := by decide +kernel
theorem check66 : checkDesc cert 66 = true := by decide +kernel
theorem check67 : checkDesc cert 67 = true := by decide +kernel
theorem check68 : checkDesc cert 68 = true := by decide +kernel
theorem check69 : checkDesc cert 69 = true := by decide +kernel
theorem check70 : checkDesc cert 70 = true := by decide +kernel
theorem check71 : checkDesc cert 71 = true := by decide +kernel
theorem check72 : checkDesc cert 72 = true := by decide +kernel
theorem check73 : checkDesc cert 73 = true := by decide +kernel
theorem check74 : checkDesc cert 74 = true := by decide +kernel
theorem check75 : checkDesc cert 75 = true := by decide +kernel
theorem check76 : checkDesc cert 76 = true := by decide +kernel
theorem check77 : checkDesc cert 77 = true := by decide +kernel
theorem check78 : checkDesc cert 78 = true := by decide +kernel
theorem check79 : checkDesc cert 79 = true := by decide +kernel
theorem check80 : checkDesc cert 80 = true := by decide +kernel
theorem check81 : checkDesc cert 81 = true := by decide +kernel
theorem check82 : checkDesc cert 82 = true := by decide +kernel
theorem check83 : checkDesc cert 83 = true := by decide +kernel
theorem check84 : checkDesc cert 84 = true := by decide +kernel
theorem check85 : checkDesc cert 85 = true := by decide +kernel
theorem check86 : checkDesc cert 86 = true := by decide +kernel
theorem check87 : checkDesc cert 87 = true := by decide +kernel
theorem check88 : checkDesc cert 88 = true := by decide +kernel
theorem check89 : checkDesc cert 89 = true := by decide +kernel
theorem check90 : checkDesc cert 90 = true := by decide +kernel
theorem check91 : checkDesc cert 91 = true := by decide +kernel
theorem check92 : checkDesc cert 92 = true := by decide +kernel
theorem check93 : checkDesc cert 93 = true := by decide +kernel
theorem check94 : checkDesc cert 94 = true := by decide +kernel
theorem check95 : checkDesc cert 95 = true := by decide +kernel
theorem check96 : checkDesc cert 96 = true := by decide +kernel
theorem check97 : checkDesc cert 97 = true := by decide +kernel
theorem check98 : checkDesc cert 98 = true := by decide +kernel
theorem check99 : checkDesc cert 99 = true := by decide +kernel
theorem check100 : checkDesc cert 100 = true := by decide +kernel
theorem check101 : checkDesc cert 101 = true := by decide +kernel
theorem check102 : checkDesc cert 102 = true := by decide +kernel
theorem check103 : checkDesc cert 103 = true := by decide +kernel
theorem check104 : checkDesc cert 104 = true := by decide +kernel
theorem check105 : checkDesc cert 105 = true := by decide +kernel
theorem check106 : checkDesc cert 106 = true := by decide +kernel
theorem check107 : checkDesc cert 107 = true := by decide +kernel
theorem check108 : checkDesc cert 108 = true := by decide +kernel
theorem check109 : checkDesc cert 109 = true := by decide +kernel
theorem check110 : checkDesc cert 110 = true := by decide +kernel
theorem check111 : checkDesc cert 111 = true := by decide +kernel
theorem check112 : checkDesc cert 112 = true := by decide +kernel
theorem check113 : checkDesc cert 113 = true := by decide +kernel
theorem check114 : checkDesc cert 114 = true := by decide +kernel
theorem check115 : checkDesc cert 115 = true := by decide +kernel
theorem check116 : checkDesc cert 116 = true := by decide +kernel
theorem check117 : checkDesc cert 117 = true := by decide +kernel
theorem check118 : checkDesc cert 118 = true := by decide +kernel
theorem check119 : checkDesc cert 119 = true := by decide +kernel
theorem check120 : checkDesc cert 120 = true := by decide +kernel
theorem check121 : checkDesc cert 121 = true := by decide +kernel
theorem check122 : checkDesc cert 122 = true := by decide +kernel
theorem check123 : checkDesc cert 123 = true := by decide +kernel
theorem check124 : checkDesc cert 124 = true := by decide +kernel
theorem check125 : checkDesc cert 125 = true := by decide +kernel
theorem check126 : checkDesc cert 126 = true := by decide +kernel
theorem check127 : checkDesc cert 127 = true := by decide +kernel
theorem check128 : checkDesc cert 128 = true := by decide +kernel
theorem check129 : checkDesc cert 129 = true := by decide +kernel
theorem check130 : checkDesc cert 130 = true := by decide +kernel
theorem check131 : checkDesc cert 131 = true := by decide +kernel
theorem check132 : checkDesc cert 132 = true := by decide +kernel
theorem check133 : checkDesc cert 133 = true := by decide +kernel
theorem check134 : checkDesc cert 134 = true := by decide +kernel
theorem check135 : checkDesc cert 135 = true := by decide +kernel
theorem check136 : checkDesc cert 136 = true := by decide +kernel
theorem check137 : checkDesc cert 137 = true := by decide +kernel
theorem check138 : checkDesc cert 138 = true := by decide +kernel
theorem check139 : checkDesc cert 139 = true := by decide +kernel
theorem check140 : checkDesc cert 140 = true := by decide +kernel
theorem check141 : checkDesc cert 141 = true := by decide +kernel
theorem check142 : checkDesc cert 142 = true := by decide +kernel
theorem check143 : checkDesc cert 143 = true := by decide +kernel
theorem check144 : checkDesc cert 144 = true := by decide +kernel
theorem check145 : checkDesc cert 145 = true := by decide +kernel
theorem check146 : checkDesc cert 146 = true := by decide +kernel
theorem check147 : checkDesc cert 147 = true := by decide +kernel
theorem check148 : checkDesc cert 148 = true := by decide +kernel
theorem check149 : checkDesc cert 149 = true := by decide +kernel
theorem check150 : checkDesc cert 150 = true := by decide +kernel
theorem check151 : checkDesc cert 151 = true := by decide +kernel
theorem check152 : checkDesc cert 152 = true := by decide +kernel
theorem check153 : checkDesc cert 153 = true := by decide +kernel
theorem check154 : checkDesc cert 154 = true := by decide +kernel
theorem check155 : checkDesc cert 155 = true := by decide +kernel
theorem check156 : checkDesc cert 156 = true := by decide +kernel
theorem check157 : checkDesc cert 157 = true := by decide +kernel
theorem check158 : checkDesc cert 158 = true := by decide +kernel
theorem check159 : checkDesc cert 159 = true := by decide +kernel
theorem check160 : checkDesc cert 160 = true := by decide +kernel
theorem check161 : checkDesc cert 161 = true := by decide +kernel
theorem check162 : checkDesc cert 162 = true := by decide +kernel
theorem check163 : checkDesc cert 163 = true := by decide +kernel
theorem check164 : checkDesc cert 164 = true := by decide +kernel
theorem check165 : checkDesc cert 165 = true := by decide +kernel
theorem check166 : checkDesc cert 166 = true := by decide +kernel
theorem check167 : checkDesc cert 167 = true := by decide +kernel
theorem check168 : checkDesc cert 168 = true := by decide +kernel
theorem check169 : checkDesc cert 169 = true := by decide +kernel
theorem check170 : checkDesc cert 170 = true := by decide +kernel
theorem check171 : checkDesc cert 171 = true := by decide +kernel
theorem check172 : checkDesc cert 172 = true := by decide +kernel
theorem check173 : checkDesc cert 173 = true := by decide +kernel
theorem check174 : checkDesc cert 174 = true := by decide +kernel
theorem check175 : checkDesc cert 175 = true := by decide +kernel
theorem check176 : checkDesc cert 176 = true := by decide +kernel
theorem check177 : checkDesc cert 177 = true := by decide +kernel
theorem check178 : checkDesc cert 178 = true := by decide +kernel
theorem check179 : checkDesc cert 179 = true := by decide +kernel
theorem checked : Checked cert := by
  intro d hd
  rw [descSize] at hd
  by_cases h0_180 : d < 90
  ·
    by_cases h0_90 : d < 45
    ·
      by_cases h0_45 : d < 22
      ·
        by_cases h0_22 : d < 11
        ·
          by_cases h0_11 : d < 5
          ·
            by_cases h0_5 : d < 2
            ·
              by_cases h0_2 : d < 1
              ·
                have he : d = 0 := by omega
                subst d
                exact check0
              ·
                have he : d = 1 := by omega
                subst d
                exact check1
            ·
              by_cases h2_5 : d < 3
              ·
                have he : d = 2 := by omega
                subst d
                exact check2
              ·
                by_cases h3_5 : d < 4
                ·
                  have he : d = 3 := by omega
                  subst d
                  exact check3
                ·
                  have he : d = 4 := by omega
                  subst d
                  exact check4
          ·
            by_cases h5_11 : d < 8
            ·
              by_cases h5_8 : d < 6
              ·
                have he : d = 5 := by omega
                subst d
                exact check5
              ·
                by_cases h6_8 : d < 7
                ·
                  have he : d = 6 := by omega
                  subst d
                  exact check6
                ·
                  have he : d = 7 := by omega
                  subst d
                  exact check7
            ·
              by_cases h8_11 : d < 9
              ·
                have he : d = 8 := by omega
                subst d
                exact check8
              ·
                by_cases h9_11 : d < 10
                ·
                  have he : d = 9 := by omega
                  subst d
                  exact check9
                ·
                  have he : d = 10 := by omega
                  subst d
                  exact check10
        ·
          by_cases h11_22 : d < 16
          ·
            by_cases h11_16 : d < 13
            ·
              by_cases h11_13 : d < 12
              ·
                have he : d = 11 := by omega
                subst d
                exact check11
              ·
                have he : d = 12 := by omega
                subst d
                exact check12
            ·
              by_cases h13_16 : d < 14
              ·
                have he : d = 13 := by omega
                subst d
                exact check13
              ·
                by_cases h14_16 : d < 15
                ·
                  have he : d = 14 := by omega
                  subst d
                  exact check14
                ·
                  have he : d = 15 := by omega
                  subst d
                  exact check15
          ·
            by_cases h16_22 : d < 19
            ·
              by_cases h16_19 : d < 17
              ·
                have he : d = 16 := by omega
                subst d
                exact check16
              ·
                by_cases h17_19 : d < 18
                ·
                  have he : d = 17 := by omega
                  subst d
                  exact check17
                ·
                  have he : d = 18 := by omega
                  subst d
                  exact check18
            ·
              by_cases h19_22 : d < 20
              ·
                have he : d = 19 := by omega
                subst d
                exact check19
              ·
                by_cases h20_22 : d < 21
                ·
                  have he : d = 20 := by omega
                  subst d
                  exact check20
                ·
                  have he : d = 21 := by omega
                  subst d
                  exact check21
      ·
        by_cases h22_45 : d < 33
        ·
          by_cases h22_33 : d < 27
          ·
            by_cases h22_27 : d < 24
            ·
              by_cases h22_24 : d < 23
              ·
                have he : d = 22 := by omega
                subst d
                exact check22
              ·
                have he : d = 23 := by omega
                subst d
                exact check23
            ·
              by_cases h24_27 : d < 25
              ·
                have he : d = 24 := by omega
                subst d
                exact check24
              ·
                by_cases h25_27 : d < 26
                ·
                  have he : d = 25 := by omega
                  subst d
                  exact check25
                ·
                  have he : d = 26 := by omega
                  subst d
                  exact check26
          ·
            by_cases h27_33 : d < 30
            ·
              by_cases h27_30 : d < 28
              ·
                have he : d = 27 := by omega
                subst d
                exact check27
              ·
                by_cases h28_30 : d < 29
                ·
                  have he : d = 28 := by omega
                  subst d
                  exact check28
                ·
                  have he : d = 29 := by omega
                  subst d
                  exact check29
            ·
              by_cases h30_33 : d < 31
              ·
                have he : d = 30 := by omega
                subst d
                exact check30
              ·
                by_cases h31_33 : d < 32
                ·
                  have he : d = 31 := by omega
                  subst d
                  exact check31
                ·
                  have he : d = 32 := by omega
                  subst d
                  exact check32
        ·
          by_cases h33_45 : d < 39
          ·
            by_cases h33_39 : d < 36
            ·
              by_cases h33_36 : d < 34
              ·
                have he : d = 33 := by omega
                subst d
                exact check33
              ·
                by_cases h34_36 : d < 35
                ·
                  have he : d = 34 := by omega
                  subst d
                  exact check34
                ·
                  have he : d = 35 := by omega
                  subst d
                  exact check35
            ·
              by_cases h36_39 : d < 37
              ·
                have he : d = 36 := by omega
                subst d
                exact check36
              ·
                by_cases h37_39 : d < 38
                ·
                  have he : d = 37 := by omega
                  subst d
                  exact check37
                ·
                  have he : d = 38 := by omega
                  subst d
                  exact check38
          ·
            by_cases h39_45 : d < 42
            ·
              by_cases h39_42 : d < 40
              ·
                have he : d = 39 := by omega
                subst d
                exact check39
              ·
                by_cases h40_42 : d < 41
                ·
                  have he : d = 40 := by omega
                  subst d
                  exact check40
                ·
                  have he : d = 41 := by omega
                  subst d
                  exact check41
            ·
              by_cases h42_45 : d < 43
              ·
                have he : d = 42 := by omega
                subst d
                exact check42
              ·
                by_cases h43_45 : d < 44
                ·
                  have he : d = 43 := by omega
                  subst d
                  exact check43
                ·
                  have he : d = 44 := by omega
                  subst d
                  exact check44
    ·
      by_cases h45_90 : d < 67
      ·
        by_cases h45_67 : d < 56
        ·
          by_cases h45_56 : d < 50
          ·
            by_cases h45_50 : d < 47
            ·
              by_cases h45_47 : d < 46
              ·
                have he : d = 45 := by omega
                subst d
                exact check45
              ·
                have he : d = 46 := by omega
                subst d
                exact check46
            ·
              by_cases h47_50 : d < 48
              ·
                have he : d = 47 := by omega
                subst d
                exact check47
              ·
                by_cases h48_50 : d < 49
                ·
                  have he : d = 48 := by omega
                  subst d
                  exact check48
                ·
                  have he : d = 49 := by omega
                  subst d
                  exact check49
          ·
            by_cases h50_56 : d < 53
            ·
              by_cases h50_53 : d < 51
              ·
                have he : d = 50 := by omega
                subst d
                exact check50
              ·
                by_cases h51_53 : d < 52
                ·
                  have he : d = 51 := by omega
                  subst d
                  exact check51
                ·
                  have he : d = 52 := by omega
                  subst d
                  exact check52
            ·
              by_cases h53_56 : d < 54
              ·
                have he : d = 53 := by omega
                subst d
                exact check53
              ·
                by_cases h54_56 : d < 55
                ·
                  have he : d = 54 := by omega
                  subst d
                  exact check54
                ·
                  have he : d = 55 := by omega
                  subst d
                  exact check55
        ·
          by_cases h56_67 : d < 61
          ·
            by_cases h56_61 : d < 58
            ·
              by_cases h56_58 : d < 57
              ·
                have he : d = 56 := by omega
                subst d
                exact check56
              ·
                have he : d = 57 := by omega
                subst d
                exact check57
            ·
              by_cases h58_61 : d < 59
              ·
                have he : d = 58 := by omega
                subst d
                exact check58
              ·
                by_cases h59_61 : d < 60
                ·
                  have he : d = 59 := by omega
                  subst d
                  exact check59
                ·
                  have he : d = 60 := by omega
                  subst d
                  exact check60
          ·
            by_cases h61_67 : d < 64
            ·
              by_cases h61_64 : d < 62
              ·
                have he : d = 61 := by omega
                subst d
                exact check61
              ·
                by_cases h62_64 : d < 63
                ·
                  have he : d = 62 := by omega
                  subst d
                  exact check62
                ·
                  have he : d = 63 := by omega
                  subst d
                  exact check63
            ·
              by_cases h64_67 : d < 65
              ·
                have he : d = 64 := by omega
                subst d
                exact check64
              ·
                by_cases h65_67 : d < 66
                ·
                  have he : d = 65 := by omega
                  subst d
                  exact check65
                ·
                  have he : d = 66 := by omega
                  subst d
                  exact check66
      ·
        by_cases h67_90 : d < 78
        ·
          by_cases h67_78 : d < 72
          ·
            by_cases h67_72 : d < 69
            ·
              by_cases h67_69 : d < 68
              ·
                have he : d = 67 := by omega
                subst d
                exact check67
              ·
                have he : d = 68 := by omega
                subst d
                exact check68
            ·
              by_cases h69_72 : d < 70
              ·
                have he : d = 69 := by omega
                subst d
                exact check69
              ·
                by_cases h70_72 : d < 71
                ·
                  have he : d = 70 := by omega
                  subst d
                  exact check70
                ·
                  have he : d = 71 := by omega
                  subst d
                  exact check71
          ·
            by_cases h72_78 : d < 75
            ·
              by_cases h72_75 : d < 73
              ·
                have he : d = 72 := by omega
                subst d
                exact check72
              ·
                by_cases h73_75 : d < 74
                ·
                  have he : d = 73 := by omega
                  subst d
                  exact check73
                ·
                  have he : d = 74 := by omega
                  subst d
                  exact check74
            ·
              by_cases h75_78 : d < 76
              ·
                have he : d = 75 := by omega
                subst d
                exact check75
              ·
                by_cases h76_78 : d < 77
                ·
                  have he : d = 76 := by omega
                  subst d
                  exact check76
                ·
                  have he : d = 77 := by omega
                  subst d
                  exact check77
        ·
          by_cases h78_90 : d < 84
          ·
            by_cases h78_84 : d < 81
            ·
              by_cases h78_81 : d < 79
              ·
                have he : d = 78 := by omega
                subst d
                exact check78
              ·
                by_cases h79_81 : d < 80
                ·
                  have he : d = 79 := by omega
                  subst d
                  exact check79
                ·
                  have he : d = 80 := by omega
                  subst d
                  exact check80
            ·
              by_cases h81_84 : d < 82
              ·
                have he : d = 81 := by omega
                subst d
                exact check81
              ·
                by_cases h82_84 : d < 83
                ·
                  have he : d = 82 := by omega
                  subst d
                  exact check82
                ·
                  have he : d = 83 := by omega
                  subst d
                  exact check83
          ·
            by_cases h84_90 : d < 87
            ·
              by_cases h84_87 : d < 85
              ·
                have he : d = 84 := by omega
                subst d
                exact check84
              ·
                by_cases h85_87 : d < 86
                ·
                  have he : d = 85 := by omega
                  subst d
                  exact check85
                ·
                  have he : d = 86 := by omega
                  subst d
                  exact check86
            ·
              by_cases h87_90 : d < 88
              ·
                have he : d = 87 := by omega
                subst d
                exact check87
              ·
                by_cases h88_90 : d < 89
                ·
                  have he : d = 88 := by omega
                  subst d
                  exact check88
                ·
                  have he : d = 89 := by omega
                  subst d
                  exact check89
  ·
    by_cases h90_180 : d < 135
    ·
      by_cases h90_135 : d < 112
      ·
        by_cases h90_112 : d < 101
        ·
          by_cases h90_101 : d < 95
          ·
            by_cases h90_95 : d < 92
            ·
              by_cases h90_92 : d < 91
              ·
                have he : d = 90 := by omega
                subst d
                exact check90
              ·
                have he : d = 91 := by omega
                subst d
                exact check91
            ·
              by_cases h92_95 : d < 93
              ·
                have he : d = 92 := by omega
                subst d
                exact check92
              ·
                by_cases h93_95 : d < 94
                ·
                  have he : d = 93 := by omega
                  subst d
                  exact check93
                ·
                  have he : d = 94 := by omega
                  subst d
                  exact check94
          ·
            by_cases h95_101 : d < 98
            ·
              by_cases h95_98 : d < 96
              ·
                have he : d = 95 := by omega
                subst d
                exact check95
              ·
                by_cases h96_98 : d < 97
                ·
                  have he : d = 96 := by omega
                  subst d
                  exact check96
                ·
                  have he : d = 97 := by omega
                  subst d
                  exact check97
            ·
              by_cases h98_101 : d < 99
              ·
                have he : d = 98 := by omega
                subst d
                exact check98
              ·
                by_cases h99_101 : d < 100
                ·
                  have he : d = 99 := by omega
                  subst d
                  exact check99
                ·
                  have he : d = 100 := by omega
                  subst d
                  exact check100
        ·
          by_cases h101_112 : d < 106
          ·
            by_cases h101_106 : d < 103
            ·
              by_cases h101_103 : d < 102
              ·
                have he : d = 101 := by omega
                subst d
                exact check101
              ·
                have he : d = 102 := by omega
                subst d
                exact check102
            ·
              by_cases h103_106 : d < 104
              ·
                have he : d = 103 := by omega
                subst d
                exact check103
              ·
                by_cases h104_106 : d < 105
                ·
                  have he : d = 104 := by omega
                  subst d
                  exact check104
                ·
                  have he : d = 105 := by omega
                  subst d
                  exact check105
          ·
            by_cases h106_112 : d < 109
            ·
              by_cases h106_109 : d < 107
              ·
                have he : d = 106 := by omega
                subst d
                exact check106
              ·
                by_cases h107_109 : d < 108
                ·
                  have he : d = 107 := by omega
                  subst d
                  exact check107
                ·
                  have he : d = 108 := by omega
                  subst d
                  exact check108
            ·
              by_cases h109_112 : d < 110
              ·
                have he : d = 109 := by omega
                subst d
                exact check109
              ·
                by_cases h110_112 : d < 111
                ·
                  have he : d = 110 := by omega
                  subst d
                  exact check110
                ·
                  have he : d = 111 := by omega
                  subst d
                  exact check111
      ·
        by_cases h112_135 : d < 123
        ·
          by_cases h112_123 : d < 117
          ·
            by_cases h112_117 : d < 114
            ·
              by_cases h112_114 : d < 113
              ·
                have he : d = 112 := by omega
                subst d
                exact check112
              ·
                have he : d = 113 := by omega
                subst d
                exact check113
            ·
              by_cases h114_117 : d < 115
              ·
                have he : d = 114 := by omega
                subst d
                exact check114
              ·
                by_cases h115_117 : d < 116
                ·
                  have he : d = 115 := by omega
                  subst d
                  exact check115
                ·
                  have he : d = 116 := by omega
                  subst d
                  exact check116
          ·
            by_cases h117_123 : d < 120
            ·
              by_cases h117_120 : d < 118
              ·
                have he : d = 117 := by omega
                subst d
                exact check117
              ·
                by_cases h118_120 : d < 119
                ·
                  have he : d = 118 := by omega
                  subst d
                  exact check118
                ·
                  have he : d = 119 := by omega
                  subst d
                  exact check119
            ·
              by_cases h120_123 : d < 121
              ·
                have he : d = 120 := by omega
                subst d
                exact check120
              ·
                by_cases h121_123 : d < 122
                ·
                  have he : d = 121 := by omega
                  subst d
                  exact check121
                ·
                  have he : d = 122 := by omega
                  subst d
                  exact check122
        ·
          by_cases h123_135 : d < 129
          ·
            by_cases h123_129 : d < 126
            ·
              by_cases h123_126 : d < 124
              ·
                have he : d = 123 := by omega
                subst d
                exact check123
              ·
                by_cases h124_126 : d < 125
                ·
                  have he : d = 124 := by omega
                  subst d
                  exact check124
                ·
                  have he : d = 125 := by omega
                  subst d
                  exact check125
            ·
              by_cases h126_129 : d < 127
              ·
                have he : d = 126 := by omega
                subst d
                exact check126
              ·
                by_cases h127_129 : d < 128
                ·
                  have he : d = 127 := by omega
                  subst d
                  exact check127
                ·
                  have he : d = 128 := by omega
                  subst d
                  exact check128
          ·
            by_cases h129_135 : d < 132
            ·
              by_cases h129_132 : d < 130
              ·
                have he : d = 129 := by omega
                subst d
                exact check129
              ·
                by_cases h130_132 : d < 131
                ·
                  have he : d = 130 := by omega
                  subst d
                  exact check130
                ·
                  have he : d = 131 := by omega
                  subst d
                  exact check131
            ·
              by_cases h132_135 : d < 133
              ·
                have he : d = 132 := by omega
                subst d
                exact check132
              ·
                by_cases h133_135 : d < 134
                ·
                  have he : d = 133 := by omega
                  subst d
                  exact check133
                ·
                  have he : d = 134 := by omega
                  subst d
                  exact check134
    ·
      by_cases h135_180 : d < 157
      ·
        by_cases h135_157 : d < 146
        ·
          by_cases h135_146 : d < 140
          ·
            by_cases h135_140 : d < 137
            ·
              by_cases h135_137 : d < 136
              ·
                have he : d = 135 := by omega
                subst d
                exact check135
              ·
                have he : d = 136 := by omega
                subst d
                exact check136
            ·
              by_cases h137_140 : d < 138
              ·
                have he : d = 137 := by omega
                subst d
                exact check137
              ·
                by_cases h138_140 : d < 139
                ·
                  have he : d = 138 := by omega
                  subst d
                  exact check138
                ·
                  have he : d = 139 := by omega
                  subst d
                  exact check139
          ·
            by_cases h140_146 : d < 143
            ·
              by_cases h140_143 : d < 141
              ·
                have he : d = 140 := by omega
                subst d
                exact check140
              ·
                by_cases h141_143 : d < 142
                ·
                  have he : d = 141 := by omega
                  subst d
                  exact check141
                ·
                  have he : d = 142 := by omega
                  subst d
                  exact check142
            ·
              by_cases h143_146 : d < 144
              ·
                have he : d = 143 := by omega
                subst d
                exact check143
              ·
                by_cases h144_146 : d < 145
                ·
                  have he : d = 144 := by omega
                  subst d
                  exact check144
                ·
                  have he : d = 145 := by omega
                  subst d
                  exact check145
        ·
          by_cases h146_157 : d < 151
          ·
            by_cases h146_151 : d < 148
            ·
              by_cases h146_148 : d < 147
              ·
                have he : d = 146 := by omega
                subst d
                exact check146
              ·
                have he : d = 147 := by omega
                subst d
                exact check147
            ·
              by_cases h148_151 : d < 149
              ·
                have he : d = 148 := by omega
                subst d
                exact check148
              ·
                by_cases h149_151 : d < 150
                ·
                  have he : d = 149 := by omega
                  subst d
                  exact check149
                ·
                  have he : d = 150 := by omega
                  subst d
                  exact check150
          ·
            by_cases h151_157 : d < 154
            ·
              by_cases h151_154 : d < 152
              ·
                have he : d = 151 := by omega
                subst d
                exact check151
              ·
                by_cases h152_154 : d < 153
                ·
                  have he : d = 152 := by omega
                  subst d
                  exact check152
                ·
                  have he : d = 153 := by omega
                  subst d
                  exact check153
            ·
              by_cases h154_157 : d < 155
              ·
                have he : d = 154 := by omega
                subst d
                exact check154
              ·
                by_cases h155_157 : d < 156
                ·
                  have he : d = 155 := by omega
                  subst d
                  exact check155
                ·
                  have he : d = 156 := by omega
                  subst d
                  exact check156
      ·
        by_cases h157_180 : d < 168
        ·
          by_cases h157_168 : d < 162
          ·
            by_cases h157_162 : d < 159
            ·
              by_cases h157_159 : d < 158
              ·
                have he : d = 157 := by omega
                subst d
                exact check157
              ·
                have he : d = 158 := by omega
                subst d
                exact check158
            ·
              by_cases h159_162 : d < 160
              ·
                have he : d = 159 := by omega
                subst d
                exact check159
              ·
                by_cases h160_162 : d < 161
                ·
                  have he : d = 160 := by omega
                  subst d
                  exact check160
                ·
                  have he : d = 161 := by omega
                  subst d
                  exact check161
          ·
            by_cases h162_168 : d < 165
            ·
              by_cases h162_165 : d < 163
              ·
                have he : d = 162 := by omega
                subst d
                exact check162
              ·
                by_cases h163_165 : d < 164
                ·
                  have he : d = 163 := by omega
                  subst d
                  exact check163
                ·
                  have he : d = 164 := by omega
                  subst d
                  exact check164
            ·
              by_cases h165_168 : d < 166
              ·
                have he : d = 165 := by omega
                subst d
                exact check165
              ·
                by_cases h166_168 : d < 167
                ·
                  have he : d = 166 := by omega
                  subst d
                  exact check166
                ·
                  have he : d = 167 := by omega
                  subst d
                  exact check167
        ·
          by_cases h168_180 : d < 174
          ·
            by_cases h168_174 : d < 171
            ·
              by_cases h168_171 : d < 169
              ·
                have he : d = 168 := by omega
                subst d
                exact check168
              ·
                by_cases h169_171 : d < 170
                ·
                  have he : d = 169 := by omega
                  subst d
                  exact check169
                ·
                  have he : d = 170 := by omega
                  subst d
                  exact check170
            ·
              by_cases h171_174 : d < 172
              ·
                have he : d = 171 := by omega
                subst d
                exact check171
              ·
                by_cases h172_174 : d < 173
                ·
                  have he : d = 172 := by omega
                  subst d
                  exact check172
                ·
                  have he : d = 173 := by omega
                  subst d
                  exact check173
          ·
            by_cases h174_180 : d < 177
            ·
              by_cases h174_177 : d < 175
              ·
                have he : d = 174 := by omega
                subst d
                exact check174
              ·
                by_cases h175_177 : d < 176
                ·
                  have he : d = 175 := by omega
                  subst d
                  exact check175
                ·
                  have he : d = 176 := by omega
                  subst d
                  exact check176
            ·
              by_cases h177_180 : d < 178
              ·
                have he : d = 177 := by omega
                subst d
                exact check177
              ·
                by_cases h178_180 : d < 179
                ·
                  have he : d = 178 := by omega
                  subst d
                  exact check178
                ·
                  have he : d = 179 := by omega
                  subst d
                  exact check179

#print axioms checked
end BB6.Agent10F22P113WordSafety

